import Proofs.NumberField.NumberFieldPlaceMvpoly67
import Proofs.NumberField.NumberFieldPlaceValuationLe4
import Proofs.NumberField.NumberFieldPlaceFinrankLe33

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.One
open NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain
open aux_sym_5167.Flat.AuxNs21.AuxNs788 (aux_sym_505 aux_le_lem_2421 aux_sym_285 ideal_log_eq_of_finset_lem norm_log_eq_of_finset_lem_2 place_norm_eq_lem
  le_of_place_lem_115 le_of_place_lem_5 le_of_place_lem_71)

namespace AuxNs788
variable {F : Type} [Field F] [NumberField F]

def auxDef_10579 (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

def auxDef_11110 (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

theorem aux_eq_lem_10228 (o : Fin 3 → ℕ) : o (auxDef_10579 o) = max (o 0) (max (o 1) (o 2)) := by
  unfold auxDef_10579
  split_ifs <;> omega

theorem aux_lem_1866 {R : Type} [CommRing R] (a b : R) : aux_sym_215 0 a b = b := by simp [aux_sym_215, aux_sym_196]

theorem aux_eq_lem_14422 {R : Type} [CommRing R] (a b : R) : aux_sym_215 1 a b = b - a := by simp [aux_sym_215, aux_sym_196]

theorem aux_eq_lem_14203 {R : Type} [CommRing R] (a b : R) : aux_sym_215 2 a b = b + a := by simp [aux_sym_215, aux_sym_196]

theorem aux_lem_136 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_61 v (x * y) = aux_sym_61 v x + aux_sym_61 v y := by
  unfold aux_sym_61
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

theorem aux_eq_lem_197 : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

theorem aux_sym_6403 (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

theorem log_le_of_exp_lem_10 {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have aux_sym_7858 : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have aux_sym_1247 := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, aux_sym_7858] at aux_sym_1247
  linarith

theorem aux_le_lem_4 {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have h_step_37854 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg h_step_37854 hB0]

theorem aux_lem_1573 (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (auxDef_11110 V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (auxDef_11110 V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have aux_sym_7933 := hl 0
  have l1 := hl 1
  have aux_sym_1247 := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold auxDef_11110
  split_ifs with c1 c2 aux_sym_10146 <;> (try push_neg at *) <;>
    first
    | (have k := log_le_of_exp_lem_10 hP p2 p1 hPe (aux_le_lem_4 hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := log_le_of_exp_lem_10 hP p0 p1 hPe (aux_le_lem_4 hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := log_le_of_exp_lem_10 hP p2 p0 hPe (aux_le_lem_4 hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end AuxNs788

open AuxNs788 in
theorem aux_lem_20270 : AuxNs788 := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [aux_lem_1866] using hl 0
  have hp : b - a ≠ 0 := by simpa [aux_eq_lem_14422] using hl 1
  have hc : b + a ≠ 0 := by simpa [aux_eq_lem_14203] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have h_step_37999 : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff h_step_37999, ← hx2]
    push_cast [aux_eq_lem_197]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, aux_sym_5924⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have h_step_31930 : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (aux_sym_5924 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have h_step_16072 : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (aux_sym_5924 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have h_step_31689 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    h_step_16072 v (Ideal.mul_mem_left _ _ h)
  have h_step_30582 : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (aux_sym_5924 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have h_step_19709 : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (aux_sym_5924 v).2 (Ideal.mul_mem_left _ _ h)
  have aux_sym_7729 : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (aux_sym_61 v z : ℝ) * aux_sym_127 v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz h_step_36618 => (norm_log_eq_of_finset_lem_2 hz T h_step_36618).trans (place_norm_eq_lem hz)
  have h_step_55830 := aux_sym_7729 b hb h_step_31689
  have h_step_20505 := aux_sym_7729 (b - a) hp h_step_30582
  have h_step_9012 := aux_sym_7729 (b + a) hc h_step_19709
  have h_step_48456 : ∑ v ∈ T, (aux_sym_61 v (2 : 𝓞 F) : ℝ) * aux_sym_127 v = d * Real.log 2 := by
    rw [aux_sym_7729 2 h2 h_step_31930, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [aux_eq_lem_197, aux_sym_6403]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [aux_eq_lem_197]; ring, map_mul, aux_sym_6403]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * aux_sym_4157.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have h_step_20790 := aux_sym_5167.F.aux_lem_19110 F (b - a) (2 * b) hq
    unfold aux_sym_5167.F.aux_sym_4393 at h_step_20790
    rw [place_norm_eq_lem hq] at h_step_20790
    rw [h_step_20790, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have h_step_26873 : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have aux_sym_10033 := ideal_log_eq_of_finset_lem h_step_26873 T
    (fun v aux_sym_6589 => h_step_16072 v ((Ideal.dvd_iff_le.mp aux_sym_6589) (Ideal.subset_span (by simp))))
  have h_step_5457 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (aux_sym_61 v (b - a)) (aux_sym_61 v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [h_step_5457] at aux_sym_10033
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one h_step_37999]
      congr 1
      push_cast [aux_eq_lem_197]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have h_step_38920 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v aux_sym_6589
    by_contra h_step_37996
    have h := mt (aux_sym_5924 v).2 h_step_37996
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at aux_sym_6589
    simp at aux_sym_6589
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      aux_sym_61 v (b - a) = aux_sym_61 v (2 * b) ∧ aux_sym_61 v (b + a) = aux_sym_61 v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold aux_sym_61
    omega
  have h_step_26621 : ∀ v : HeightOneSpectrum (𝓞 F),
      aux_sym_61 v (aux_sym_215 (auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b)) a b) = max (aux_sym_61 v b) (max (aux_sym_61 v (b - a)) (aux_sym_61 v (b + a))) ∧
      aux_sym_61 v (2 * b) = aux_sym_61 v 2 + aux_sym_61 v b ∧
      min (aux_sym_61 v (b - a)) (aux_sym_61 v (b + a)) ≤ aux_sym_61 v (2 * b) ∧
      min (aux_sym_61 v (2 * b)) (aux_sym_61 v (b - a)) ≤ aux_sym_61 v (b + a) ∧
      min (aux_sym_61 v (2 * b)) (aux_sym_61 v (b + a)) ≤ aux_sym_61 v (b - a) := by
    intro v
    refine ⟨?_, aux_lem_136 v h2 hb, ?_, ?_, ?_⟩
    · have h := aux_eq_lem_10228 (fun i => aux_sym_61 v (aux_sym_215 i a b))
      simp only [aux_lem_1866, aux_eq_lem_14422, aux_eq_lem_14203] at h
      exact h
    · have h := aux_le_lem_2421 v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := aux_le_lem_2421 v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [aux_sym_285, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := aux_le_lem_2421 v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [aux_sym_285, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with h_step_38171
  refine ⟨S, fun v => auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b),
    fun w => auxDef_11110 fun i => w ((aux_sym_215 i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (aux_sym_61 v b : ℝ) * aux_sym_127 v + (aux_sym_61 v (b - a) : ℝ) * aux_sym_127 v + (aux_sym_61 v (b + a) : ℝ) * aux_sym_127 v ≤
        (if v ∈ S then (aux_sym_61 v (aux_sym_215 (auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b)) a b) : ℝ) * aux_sym_127 v else 0) +
        3 * (((min (aux_sym_61 v (b - a)) (aux_sym_61 v (2 * b)) : ℕ) : ℝ) * aux_sym_127 v) + (aux_sym_61 v (2 : 𝓞 F) : ℝ) * aux_sym_127 v ∧
      (if v ∈ S then (aux_sym_61 v (aux_sym_215 (auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b)) a b) : ℝ) * aux_sym_127 v else 0) ≤
        (aux_sym_61 v b : ℝ) * aux_sym_127 v + (aux_sym_61 v (b - a) : ℝ) * aux_sym_127 v + (aux_sym_61 v (b + a) : ℝ) * aux_sym_127 v := by
    intro v aux_sym_6589
    obtain ⟨hM, hu, u1, aux_sym_8753, aux_sym_10939⟩ := h_step_26621 v
    have hm := aux_sym_505 v
    by_cases h_step_36671 : v ∈ S
    · rw [if_pos h_step_36671]
      have n1 : aux_sym_61 v b + aux_sym_61 v (b - a) + aux_sym_61 v (b + a) ≤
          aux_sym_61 v (aux_sym_215 (auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b)) a b) +
            3 * min (aux_sym_61 v (b - a)) (aux_sym_61 v (2 * b)) + aux_sym_61 v (2 : 𝓞 F) := by
        rw [hM]; omega
      have aux_sym_6544 : aux_sym_61 v (aux_sym_215 (auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b)) a b) ≤
          aux_sym_61 v b + aux_sym_61 v (b - a) + aux_sym_61 v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 aux_sym_6544) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [if_neg h_step_36671]
      rw [h_step_38171, Finset.mem_filter, not_and, not_or, not_not, not_not] at h_step_36671
      obtain ⟨e1, e2⟩ := h_step_36671 aux_sym_6589
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : aux_sym_61 v b + aux_sym_61 v (b - a) + aux_sym_61 v (b + a) ≤
          3 * min (aux_sym_61 v (b - a)) (aux_sym_61 v (2 * b)) + aux_sym_61 v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have aux_sym_1323 : (0 : ℝ) ≤ (aux_sym_61 v b : ℝ) * aux_sym_127 v := mul_nonneg (Nat.cast_nonneg _) hm
      have aux_sym_1492 : (0 : ℝ) ≤ (aux_sym_61 v (b - a) : ℝ) * aux_sym_127 v := mul_nonneg (Nat.cast_nonneg _) hm
      have aux_sym_4257 : (0 : ℝ) ≤ (aux_sym_61 v (b + a) : ℝ) * aux_sym_127 v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have h_step_53826 : ∑ v ∈ T, (if v ∈ S then (aux_sym_61 v (aux_sym_215 (auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b)) a b) : ℝ) * aux_sym_127 v
      else 0) = ∑ v ∈ S, (aux_sym_61 v (aux_sym_215 (auxDef_10579 fun i => aux_sym_61 v (aux_sym_215 i a b)) a b) : ℝ) * aux_sym_127 v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (h_step_38171 ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v aux_sym_6589 => (hprime v aux_sym_6589).1
  have K2 := Finset.sum_le_sum fun v aux_sym_6589 => (hprime v aux_sym_6589).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [h_step_53826] at K1 K2
  have h_step_12597 : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((aux_sym_215 (auxDef_11110 fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((aux_sym_215 (auxDef_11110 fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [aux_eq_lem_197]; ring]
      exact le_of_place_lem_5 w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [aux_eq_lem_197]; ring]
      exact le_of_place_lem_71 w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [aux_eq_lem_197]; ring]
      exact le_of_place_lem_71 w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((le_of_place_lem_115 w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 1 + (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 2 := by
      simp only [aux_lem_1866, aux_eq_lem_14422, aux_eq_lem_14203]; exact t0
    have s1 : (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 0 + (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 2 := by
      simp only [aux_lem_1866, aux_eq_lem_14422, aux_eq_lem_14203]; exact t1
    have s2 : (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 0 + (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) 1 := by
      simp only [aux_lem_1866, aux_eq_lem_14422, aux_eq_lem_14203]; exact t2
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_lem_1573 (fun i => w ((aux_sym_215 i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [aux_lem_1866, aux_eq_lem_14422, aux_eq_lem_14203] at aux_sym_5336 aux_sym_5555
    have m1 := mul_le_mul_of_nonneg_left aux_sym_5336 (hmn w)
    have aux_sym_1112 := mul_le_mul_of_nonneg_left aux_sym_5555 (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (h_step_12597 w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (h_step_12597 w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have h_step_21006 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) h_step_21006.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v aux_sym_6589 => h_step_38920 v aux_sym_6589
    have h_step_13447 : d * aux_sym_4157.finrankIdealLogDef_6 (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have aux_sym_6653 : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold aux_sym_4157.finrankIdealLogDef_6
      rw [← hd, mul_comm, div_mul_cancel₀ _ aux_sym_6653]
      rfl
    rw [h_step_13447, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v aux_sym_6589 => ?_) (fun v _ _ => aux_sym_505 v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (h_step_38171 ▸ aux_sym_6589)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have h_step_5780 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors h_step_5780).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (aux_sym_61 v Δ : ℝ) * aux_sym_127 v ≤ ∑ v ∈ S ∪ U, (aux_sym_61 v Δ : ℝ) * aux_sym_127 v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (aux_sym_505 v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (norm_log_eq_of_finset_lem_2 hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (place_norm_eq_lem hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_2211 Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((le_of_place_lem_115 w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * aux_sym_2211 Δ := by rw [← Finset.sum_mul, hsum]

end aux_sym_5167.Flat.One
