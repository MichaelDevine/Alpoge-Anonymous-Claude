module
public import Proofs.Galois.GaloisNumberFieldMatrix
public import Proofs.NumberField.NumberFieldValuationIdealEq5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs5265
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]

def AuxNs144 (σ : F →ₐ[ℚ] L) (w : aux_sym_7730 L) (P : aux_sym_7730 F) : Prop :=
  ∃ e : ℕ, e ≠ 0 ∧ ∀ y, P.valuation F y ^ e = w.valuation L (σ y)

theorem aux_lem_2667 (σ : F →ₐ[ℚ] L) (w : aux_sym_7730 L) : ∃ P : aux_sym_7730 F, AuxNs144 σ w P := by
  letI : Algebra F L := σ.toRingHom.toAlgebra
  haveI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  exact ⟨w.under (𝓞 F), _,
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal (w.under (𝓞 F)).ne_bot,
    fun y => HeightOneSpectrum.valuation_liesOver L (w.under (𝓞 F)) w y⟩

theorem aux_iff_lem_10 {w : aux_sym_7730 L} {q : ℕ} : Over w q ↔ q.Prime ∧ w.valuation L (q : L) < 1 := by
  rw [Over, ← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]

variable {σ : F →ₐ[ℚ] L} {w : aux_sym_7730 L} {P : aux_sym_7730 F} {q : ℕ}

theorem AuxNs144.aux_sym_59 (h : AuxNs144 σ w P) (y : F) : P.valuation F y < 1 ↔ w.valuation L (σ y) < 1 := by
  obtain ⟨e, he, h⟩ := h
  rw [← h, pow_lt_one_iff_of_nonneg zero_le' he]

theorem AuxNs144.aux_iff_lem_52 (h : AuxNs144 σ w P) (y : F) : P.valuation F y = 1 ↔ w.valuation L (σ y) = 1 := by
  obtain ⟨e, he, h⟩ := h
  rw [← h, pow_eq_one_iff_of_nonneg zero_le' he]

theorem AuxNs144.over (h : AuxNs144 σ w P) (hw : Over w q) : Over P q := by
  rw [aux_iff_lem_10] at hw ⊢
  exact ⟨hw.1, (h.aux_sym_59 _).2 (by rw [map_natCast]; exact hw.2)⟩

theorem AuxNs144.aux_eq_lem_3882 (h : AuxNs144 σ w P) (q : ℕ) (y : F) : aux_sym_7136 P q y = aux_sym_7136 w q (σ y) := by
  obtain ⟨e, he, h⟩ := h
  have key : ∀ z, (aux_sym_61 w (σ z) : ℝ) = e * aux_sym_61 P z := fun z => by
    rw [aux_sym_61, aux_sym_61, ← h, WithZero.log_pow]
    simp
  have hq := key q
  rw [map_natCast] at hq
  rw [aux_sym_7136, aux_sym_7136, key, hq, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 he)]

theorem aux_lem_27630 (hw : Over w q) : 0 < aux_sym_61 w (q : L) := by
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have := (WithZero.log_lt_log h0 one_ne_zero).2 (aux_iff_lem_10.1 hw).2
  rw [WithZero.log_one] at this
  rw [aux_sym_61]
  omega

theorem aux_eq_zero_lem_1895 {y : L} (hy : w.valuation L y = 1) : aux_sym_7136 w q y = 0 := by
  simp [aux_sym_7136, aux_sym_61, hy]

theorem aux_eq_lem_6394 (hw : Over w q) {m : ℕ} (hm : m ≠ 0) : aux_sym_7136 w q (m : L) = padicValNat q m := by
  have h0 : (aux_sym_61 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (aux_lem_27630 hw).ne'
  rw [aux_sym_7136, div_eq_iff h0, aux_sym_61, aux_sym_61, Loc.aux_eq_lem_11140 hw hm, WithZero.log_pow]
  simp

theorem aux_lem_5192 (hq : q.Prime) : ∃ w : aux_sym_7730 L, Over w q := by
  by_contra hno
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have hle : ∀ w : aux_sym_7730 L, w.valuation L (q : L)⁻¹ ≤ 1 := fun w => by
    have h1 : ¬ w.valuation L (q : L) < 1 := fun h => hno ⟨w, aux_iff_lem_10.2 ⟨hq, h⟩⟩
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 h1)
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L _ hle
  have hint : IsIntegral ℤ (algebraMap ℚ L (q : ℚ)⁻¹) := by
    rw [map_inv₀, map_natCast, ← hz]
    exact z.isIntegral_coe
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 hint)
  have aux_sym_1386 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have : (q : ℤ) * a = 1 := by
    have h : (q : ℚ) * (a : ℚ) = 1 := by
      rw [show (a : ℚ) = (q : ℚ)⁻¹ from ha, mul_inv_cancel₀ aux_sym_1386]
    exact_mod_cast h
  have h2 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg q) this
  exact hq.ne_one (by exact_mod_cast h2)

theorem aux_ne_lem_208 {y : L} (hy : y ≠ 0) :
    {q : Nat.Primes | ∃ w : aux_sym_7730 L, Over w q ∧ w.valuation L y ≠ 1}.Finite := by
  have hfin := (HeightOneSpectrum.Support.finite (𝓞 L) y).union (HeightOneSpectrum.Support.finite (𝓞 L) y⁻¹)
  refine (hfin.biUnion (t := fun w => {q : Nat.Primes | Over w q}) fun w _ => Set.Subsingleton.finite ?_).subset ?_
  · intro q hq q' hq'
    by_contra aux_sym_8036
    have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => aux_sym_8036 (Subtype.ext h)
    exact (aux_iff_lem_10.1 hq').2.ne (Loc.eq_of_coprime_lem_13 hq hc)
  · rintro q ⟨w, hw, h1⟩
    refine Set.mem_biUnion (x := w) ?_ hw
    have h0 : 0 < w.valuation L y := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
    rcases lt_or_gt_of_ne h1 with h | h
    · refine Or.inr ?_
      change 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ h0).2 h
    · exact Or.inl h

theorem eq_of_alg_hom_coprime_lem_2 {γ : L ≃ₐ[ℚ] L} {ζ : L} {N : ℕ} (hw : Over w q) (hc : Nat.Coprime q N) (hN : N ≠ 0)
    (hζ : ζ ^ N = 1) (hγ : auxDef_11916 w γ) : γ ζ = ζ := by
  have h1 : w.valuation L ζ = 1 := (pow_eq_one_iff_of_nonneg zero_le' hN).1 (by rw [← map_pow, hζ, map_one])
  have h0 : ζ ≠ 0 := by
    rintro rfl
    simp at h1
  by_contra aux_sym_8036
  set μ := γ ζ / ζ with hμ
  have h_step_50151 : μ ^ N = 1 := by rw [hμ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hμ1 : μ - 1 ≠ 0 := fun h => aux_sym_8036 ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  have aux_sym_6589 : w.valuation L μ = 1 := (pow_eq_one_iff_of_nonneg zero_le' hN).1 (by rw [← map_pow, h_step_50151, map_one])
  have hlt : w.valuation L (μ - 1) < 1 := by
    have := hγ ζ h1.le
    rwa [show γ ζ - ζ = (μ - 1) * ζ by rw [hμ]; field_simp, map_mul, h1, mul_one] at this
  have aux_sym_5406 : ∀ j : ℕ, w.valuation L (1 - μ ^ j) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 1 - μ ^ (j + 1) = μ * (1 - μ ^ j) - (μ - 1) by ring]
      exact Valuation.map_sub_lt _ (by rwa [map_mul, aux_sym_6589, one_mul]) hlt
  have hsum : ∑ j ∈ Finset.range N, μ ^ j = 0 :=
    (mul_eq_zero.1 ((geom_sum_mul μ N).trans (by rw [h_step_50151, sub_self]))).resolve_right hμ1
  have hN' : (N : L) = ∑ j ∈ Finset.range N, (1 - μ ^ j) := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have := Valuation.map_sum_lt (w.valuation L) (s := Finset.range N) one_ne_zero fun j _ => aux_sym_5406 j
  rw [← hN', Loc.eq_of_coprime_lem_13 hw hc] at this
  exact lt_irrefl _ this

theorem aux_eq_lem_2062 (v : L → ℝ) (y : L) : auxDef_2750 v y = v y + max (v (1 - y)) 0 := by
  rw [auxDef_2750]
  rcases le_total (v y) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

theorem log_le_lem_709 (hw : Over w q) :
    ∃ (aux_sym_1303 : AbsoluteValue L ℝ) (c : ℝ), Real.log 2 ≤ c ∧ ∀ y, -Real.log (aux_sym_1303 y) = c * aux_sym_7136 w q y := by
  have hb : (1 : NNReal) < 2 := one_lt_two
  have he : (1 : ℝ) ≤ aux_sym_61 w (q : L) := by exact_mod_cast aux_lem_27630 hw
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨w.adicAbv hb, aux_sym_61 w (q : L) * Real.log 2, by nlinarith, fun y => ?_⟩
  have he0 : (aux_sym_61 w (q : L) : ℝ) ≠ 0 := by linarith
  rcases eq_or_ne y 0 with rfl | hy
  · simp [aux_sym_7136, aux_sym_61]
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have : w.adicAbv hb y = (2 : ℝ) ^ WithZero.log (w.valuation L y) := by
    change ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation L y) : NNReal) : ℝ) = _
    rw [WithZeroMulInt.toNNReal_neg_apply _ h0, WithZero.toAdd_unzero_eq_log]
    simp
  rw [this, Real.log_zpow, aux_sym_7136]
  field_simp
  simp [aux_sym_61]

open Classical in
def aux_sym_4185 (P : aux_sym_7730 F) (q : ℕ) (x₀ : F) : ℝ :=
  if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (aux_sym_61 P (q : F) : ℝ) else 1

theorem aux_le_lem_3612 (hP : Over P q) (x₀ : F) : 0 ≤ aux_sym_4185 P q x₀ := by
  have he : (1 : ℝ) ≤ aux_sym_61 P (q : F) := by exact_mod_cast aux_lem_27630 hP
  rw [aux_sym_4185]
  split_ifs
  · rw [sub_nonneg, div_le_one (by linarith)]
    exact he
  · exact zero_le_one

theorem finrank_alg_hom_le_of_galois_lem [IsGalois ℚ L] (σ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤ Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := σ.toLinearMap) σ.toRingHom.injective

end aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs5265
