module
public import Proofs.NumberField.NumberFieldPlacePoly33
import Proofs.NumberField.NumberFieldFinrankEq
import Proofs.NumberField.NumberFieldFinrankLogLt3
import Proofs.General.AuxLemmas1002
import Proofs.NumberField.NumberFieldPlaceFinrankEq31

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

private theorem bijective_of_ring_hom_lem {K : Type} [Field K] [NumberField K] (τ : K →+* K) :
    Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

private theorem place_prod_of_number_field_lem {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (x : K) :
    ∏ w : InfinitePlace K, max (w (e x)) 1 ^ w.mult =
      ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
  let E : InfinitePlace K ≃ InfinitePlace K :=
    { toFun := fun w => w.comap (e : K →+* K)
      invFun := fun w => w.comap (e.symm : K →+* K)
      left_inv := fun w => InfinitePlace.ext _ _ fun y => by simp
      right_inv := fun w => InfinitePlace.ext _ _ fun y => by simp }
  refine Fintype.prod_equiv E _ _ fun w => ?_
  have hm : (w.comap (e : K →+* K)).mult = w.mult := by
    unfold InfinitePlace.mult
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mp h1) h2
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mpr h2) h1
    · rfl
  change _ = max ((w.comap (e : K →+* K)) x) 1 ^ (w.comap (e : K →+* K)).mult
  rw [hm, InfinitePlace.comap_apply]
  rfl

private theorem i_sup_eq_lem_29 (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

private theorem place_ideal_of_number_field_lem_3 {K : Type} [Field K] [NumberField K] {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 =
      ((Ideal.span (Set.range ![(n : 𝓞 K), a])).absNorm : ℝ)⁻¹ /
        ∏ᶠ v : FinitePlace K, v (n : K) := by
  have h_step_53006 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have haK : (a : K) ≠ 0 := by rw [← ha]; exact mul_ne_zero h_step_53006 hx
  have aux_sym_6589 : ∀ i, ((![(n : 𝓞 K), a] i : 𝓞 K) : K) ≠ 0 := fun i => by
    fin_cases i
    · simpa using h_step_53006
    · simpa using haK
  have aux_sym_8036 : ![(n : 𝓞 K), a] ≠ 0 := fun h => aux_sym_6589 0 (by rw [h]; simp)
  have aux_sym_8200 := absNorm_mul_finprod_finitePlace_eq_one aux_sym_8036
  have aux_sym_2202 : ∀ v : FinitePlace K, max (v x) 1 =
      (⨆ i, v ((![(n : 𝓞 K), a] i : 𝓞 K) : K)) / v (n : K) := fun v => by
    have hpos : 0 < v (n : K) := FinitePlace.pos_iff.mpr h_step_53006
    rw [i_sup_eq_lem_29, eq_div_iff hpos.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ha, map_mul]
    push_cast
    rw [mul_comm, mul_max_of_nonneg _ _ hpos.le, mul_one, max_comm]
  simp_rw [aux_sym_2202]
  rw [finprod_div_distrib (.iSup fun i => FinitePlace.hasFiniteMulSupport (aux_sym_6589 i))
    (FinitePlace.hasFiniteMulSupport h_step_53006), eq_inv_of_mul_eq_one_right aux_sym_8200]

private theorem number_field_ideal_eq_of_ring_hom_lem_2 {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (s : Set (𝓞 K)) :
    (Ideal.span (RingOfIntegers.mapRingEquiv e '' s)).absNorm = (Ideal.span s).absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (by rw [Ideal.map_span]; rfl)).toEquiv.symm

private theorem eq_of_ring_hom_lem_50 {K : Type} [Field K] [NumberField K] (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set a' : 𝓞 K := RingOfIntegers.mapRingEquiv e a
  have h_step_46708 : (n : K) * e x = a' := by
    rw [← map_natCast e n, ← map_mul, hna]
    rfl
  have hex : e x ≠ 0 := (map_ne_zero e).mpr hx
  have hrange : Set.range ![(n : 𝓞 K), a'] =
      RingOfIntegers.mapRingEquiv e '' Set.range ![(n : 𝓞 K), a] := by
    rw [← Set.range_comp]
    congr 1
    funext i
    fin_cases i
    · simp
    · rfl
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, place_prod_of_number_field_lem,
    place_ideal_of_number_field_lem_3 hex hn h_step_46708, place_ideal_of_number_field_lem_3 hx hn hna, hrange, number_field_ideal_eq_of_ring_hom_lem_2]

private theorem eq_of_number_field_ring_hom_lem_12 (hB : numberFieldFinrankDef_97) {K : Type} [Field K] [NumberField K]
    (τ : K →+* K) (y : K) : numberFieldDef_78 (τ y) = numberFieldDef_78 y := by
  rw [hB.1, hB.1, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
  have := eq_of_ring_hom_lem_50 (RingEquiv.ofBijective τ (bijective_of_ring_hom_lem τ)) y
  rw [← this]
  rfl

private theorem log_lt_lem_13 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem aux_lem_30153 : numberFieldFinrankRingHomDef_36 := by
  intro K _ _ σ τ hστ a b h ha hb h_step_37184 h_step_29025 hlt
  have hB := aux_lem_2895
  have h_step_5088 := aux_lem_31187 hB K
  have aux_sym_5944 := aux_lem_11454 hB K
  have hτ : ∀ y : K, numberFieldDef_78 (τ y) = numberFieldDef_78 y := eq_of_number_field_ring_hom_lem_12 hB τ
  have hinv : ∀ y : K, numberFieldDef_78 y⁻¹ = numberFieldDef_78 y := fun y => by
    have := aux_sym_5944 y (-1)
    simpa using this
  have aux_sym_3753 : numberFieldDef_78 (1 : K) = 0 := by
    have := aux_sym_5944 (1 : K) 0
    simpa using this
  have h_step_20594 : numberFieldDef_78 (-1 : K) = 0 := by
    have := aux_sym_5944 (-1 : K) 2
    norm_num [aux_sym_3753] at this
    linarith
  set d : ℕ := Module.finrank ℚ K
  set x : K := a * τ a * (b * τ b)⁻¹ with h_step_5469
  set β : K := x + -1 with h_step_28129
  have h_step_51269 : numberFieldDef_78 β ≤ 4 * h + Real.log 2 := by
    have h1 := (h_step_5088 x (-1)).2
    have h2 := (h_step_5088 (a * τ a) (b * τ b)⁻¹).1
    have h3 := (h_step_5088 a (τ a)).1
    have h4 := (h_step_5088 b (τ b)).1
    rw [hinv] at h2
    rw [hτ] at h3 h4
    rw [h_step_20594] at h1
    linarith
  set A : ℝ := ‖σ a‖
  set B : ℝ := ‖σ b‖
  have hA : 0 ≤ A := norm_nonneg _
  have h_step_35682 : 0 < B := lt_of_le_of_lt hA hlt
  have hsq : ∀ y : K, σ (y * τ y) = ((‖σ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [map_mul, hστ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_step_17872 : σ β = ((A ^ 2 / B ^ 2 - 1 : ℝ) : ℂ) := by
    rw [h_step_28129, h_step_5469, map_add, map_mul, map_inv₀, hsq, hsq, map_neg, map_one]
    push_cast
    ring
  have hr : A ^ 2 / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hlt hA two_ne_zero
  have h_step_35768 : ‖σ β‖ = 1 - A ^ 2 / B ^ 2 := by
    rw [h_step_17872, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have h_step_45916 : β ≠ 0 := by
    intro h0
    have : ‖σ β‖ = 0 := by rw [h0, map_zero, norm_zero]
    linarith
  have hL := aux_lem_26263 K σ β h_step_45916
  change Real.exp (-((d : ℝ) * numberFieldDef_78 β)) ≤ ‖σ β‖ at hL
  set N : ℕ := d * (4 * h + 1) with h_step_50861
  have h_step_5069 : (3 : ℝ) ^ N = Real.exp (N * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h_step_44397 : (d : ℝ) * numberFieldDef_78 β ≤ N * Real.log 3 := by
    have aux_sym_7560 := Real.log_two_lt_d9
    have h_step_27671 := log_lt_lem_13
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hN : (N : ℝ) = d * (4 * h + 1) := by rw [h_step_50861]; push_cast; ring
    rw [hN]
    have : numberFieldDef_78 β ≤ (4 * h + 1) * Real.log 3 := by nlinarith
    calc (d : ℝ) * numberFieldDef_78 β ≤ d * ((4 * h + 1) * Real.log 3) :=
          mul_le_mul_of_nonneg_left this hd
      _ = d * (4 * h + 1) * Real.log 3 := by ring
  have hε : 1 / (3 : ℝ) ^ N ≤ 1 - A ^ 2 / B ^ 2 := by
    rw [← h_step_35768, h_step_5069, one_div, ← Real.exp_neg]
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg h_step_44397)) hL
  set t : ℝ := 1 / (3 : ℝ) ^ N with h_step_40009
  have aux_sym_9449 : 0 < t := by positivity
  have aux_sym_799 : t ≤ 1 := by
    rw [h_step_40009, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hA2 : A ^ 2 ≤ (1 - t) * B ^ 2 := by
    have h' : t * B ^ 2 ≤ (1 - A ^ 2 / B ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg B)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h'
    rw [sub_mul, one_mul]
    linarith
  have hgoal : (1 - 1 / (auxDef_3594 d h : ℝ)) = 1 - t / 2 := by
    rw [h_step_40009, auxDef_3594]
    push_cast
    ring
  change A ≤ (1 - 1 / (auxDef_3594 d h : ℝ)) * B
  rw [hgoal]
  by_contra hcon
  push Not at hcon
  have hc : 0 ≤ (1 - t / 2) * B := by nlinarith
  nlinarith [mul_self_lt_mul_self hc hcon]

end aux_sym_5167.AuxNs191.AuxNs380
