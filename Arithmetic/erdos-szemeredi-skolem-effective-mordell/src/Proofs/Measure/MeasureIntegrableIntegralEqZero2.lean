module
public import Proofs.Measure.MeasureIntegralMatrix3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

open MeasureTheory Set

private lemma integral_complex_eq_zero_lem {P : ℝ} (hP : 0 < P) (k : ℤ) {c : ℂ}
    (hc : c * P = 2 * Real.pi * I * k) :
    ∫ x in Icc (0 : ℝ) P, exp (c * x) = if k = 0 then (P : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hP.le]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  split_ifs with hk
  · subst hk
    have hc0 : c = 0 := by simpa [hP'] using hc
    simp [hc0]
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
        have := Real.pi_pos.ne'
        simp [hk, I_ne_zero, this]
      exact this (by simpa using hc.symm)
    rw [integral_exp_mul_complex hc0, hc]
    have h1 : exp (2 * Real.pi * I * k) = 1 := by
      rw [show (2 : ℂ) * Real.pi * I * k = k * (2 * Real.pi * I) by ring]
      exact exp_int_mul_two_pi_mul_I k
    simp [h1]

private def complexExpProdDef (M : ℕ) (k : ℤ) (n : auxDef_8359 g → ℤ) (v : ℝ × (auxDef_8359 g → ℝ)) : ℂ :=
  exp (k * I * v.1) * ∏ p, exp (2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p)

private def auxDef_6808 (M : ℕ) (n : auxDef_8359 g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * ∑ p, (n p : ℂ) * (auxDef_10581 g p * I) / (M : ℂ) ^ 2)

private lemma continuous_lem_120 (M : ℕ) (k : ℤ) (n : auxDef_8359 g → ℤ) :
    Continuous (complexExpProdDef M k n) := by
  unfold complexExpProdDef
  fun_prop

private lemma norm_eq_lem_72 (M : ℕ) (k : ℤ) (n : auxDef_8359 g → ℤ) (v : ℝ × (auxDef_8359 g → ℝ)) :
    ‖complexExpProdDef M k n v‖ = 1 := by
  simp only [complexExpProdDef, norm_mul, norm_prod]
  have h1 : ‖exp (k * I * v.1)‖ = 1 := by
    rw [show (k : ℂ) * I * v.1 = ((k * v.1 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [show 2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p = ((2 * Real.pi * n p / M ^ 2 * v.2 p : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private lemma aux_eq_lem_8940 (M : ℕ) (k : ℤ) (n : auxDef_8359 g → ℤ) : complexExpProdDef M k n 0 = 1 := by
  simp [complexExpProdDef]

private lemma continuous_lem_113 : Continuous (complexExpDef_14 (g := g)) := by
  refine continuous_pi fun t => ?_
  cases t with
  | none => simp only [complexExpDef_14, Option.elim]; fun_prop
  | some p => simp only [complexExpDef_14, Option.elim]; fun_prop

private lemma complex_exp_lem_19 (M d d₀ : ℕ) (m m₀ : auxDef_8359 g → ℤ)
    (v : ℝ × (auxDef_8359 g → ℝ)) :
    complexDef_264 M d m (complexExpDef_14 v) * exp (-(d₀ * v.1 * I)) *
        exp (-(2 * Real.pi * I * ∑ p, (m₀ p : ℂ) * (v.2 p + auxDef_10581 g p * I) / (M : ℂ) ^ 2)) =
      auxDef_6808 M (m - m₀) * complexExpProdDef M ((d : ℤ) - d₀) (m - m₀) v := by
  simp only [complexDef_264, complexExpDef_14, auxDef_6808, complexExpProdDef, Option.elim, ← exp_nat_mul, ← exp_sum,
    ← exp_add]
  congr 1
  have hs : ∑ p, (m p : ℂ) * (v.2 p + auxDef_10581 g p * I) / (M : ℂ) ^ 2 -
      ∑ p, (m₀ p : ℂ) * (v.2 p + auxDef_10581 g p * I) / (M : ℂ) ^ 2 =
      ∑ p, ((m - m₀) p : ℂ) * (auxDef_10581 g p * I) / (M : ℂ) ^ 2 +
        ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have ht : ∑ p, 2 * Real.pi * I * ((m - m₀) p : ℂ) / (M : ℂ) ^ 2 * v.2 p =
      2 * Real.pi * I * ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ht]
  push_cast
  linear_combination (2 * Real.pi * I) * hs

private lemma integral_complex_eq_lem_15 {M : ℕ} (hM : 0 < M) (d d₀ : ℕ) (m m₀ : auxDef_8359 g → ℤ) :
    ∫ v in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : auxDef_8359 g → ℝ) (fun _ => (M : ℝ) ^ 2),
        complexExpProdDef M ((d : ℤ) - d₀) (m - m₀) v =
      if d = d₀ ∧ m = m₀ then ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (auxDef_8359 g)) : ℝ) : ℂ)
      else 0 := by
  simp only [complexExpProdDef]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun θ : ℝ => exp ((((d : ℤ) - d₀ : ℤ) : ℂ) * I * θ))
    (fun X : auxDef_8359 g → ℝ => ∏ p, exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * X p)),
    ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun p (x : ℝ) => exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x))]
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 := integral_complex_eq_zero_lem (P := 2 * Real.pi) (by positivity) ((d : ℤ) - d₀)
    (c := (((d : ℤ) - d₀ : ℤ) : ℂ) * I) (by push_cast; ring)
  have h2 : ∀ p, ∫ x in Icc (0 : ℝ) ((M : ℝ) ^ 2), exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x) =
      if (m - m₀) p = 0 then (((M : ℝ) ^ 2 : ℝ) : ℂ) else 0 := fun p =>
    integral_complex_eq_zero_lem hP _ (by push_cast; field_simp)
  simp only [Pi.zero_apply]
  rw [h1]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero]
  by_cases hd : d = d₀
  · by_cases hm : m = m₀
    · subst hd hm
      simp [Finset.prod_const, pow_mul]
    · have : ¬ ∀ i, (m - m₀) i = 0 := fun h => hm (funext fun i => sub_eq_zero.mp (h i))
      simp only [this, hm, and_false, ↓reduceIte, mul_zero]
  · have : ¬ ((d : ℤ) - d₀ = 0) := by omega
    simp [this, hd]

private lemma aux_lem_30420 (M : ℕ) : auxDef_6808 (g := g) M 0 = 1 := by
  simp [auxDef_6808]

theorem sum_eq_of_complex_norm_lem {M : ℕ} (hM : 0 < M) {F : aux_sym_765 g} {I : Type} {d : I → ℕ}
    {m : I → auxDef_8359 g → ℤ} {a : I → ℂ} (hm : ∀ i, AuxNs2141 (m i))
    (hfin : ∀ D B : ℕ, {i | d i ≤ D ∧ aux_sym_5547 (m i) ≤ B}.Finite)
    (hF : ∀ x : aux_sym_1936 g, HasSum (fun i => a i * complexDef_264 M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * complexDef_264 M (d i) (m i) x.1‖) (d₀ : ℕ) (m₀ : auxDef_8359 g → ℤ) :
    measureIntegralLinearMapDef M d₀ m₀ F = ∑' i, if d i = d₀ ∧ m i = m₀ then a i else 0 := by
  classical
  set B : Set (ℝ × (auxDef_8359 g → ℝ)) :=
    Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : auxDef_8359 g → ℝ) (fun _ => (M : ℝ) ^ 2) with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  set w : I → ℂ := fun i => a i * auxDef_6808 M (m i - m₀) with hw
  set φ : I → ℝ × (auxDef_8359 g → ℝ) → ℂ := fun i => complexExpProdDef M ((d i : ℤ) - d₀) (m i - m₀) with hφ
  have hint : ∀ v, complexExpSumDef_3 M d₀ m₀ F v = ∑' i, w i * φ i v := by
    intro v
    have aux_sym_6589 := (hF ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩).1.tsum_eq
    simp only [complexExpSumDef_3]
    rw [show AuxNs6910.aux_sym_383 F (complexExpDef_14 v) = F.1 ⟨complexExpDef_14 v, aux_mem_lem_1447 v⟩ from
      AuxNs6910.aux_eq_lem_12587 F ⟨_, aux_mem_lem_1447 v⟩, ← aux_sym_6589, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun i => ?_
    simp only [hw, hφ]
    rw [mul_assoc (a i) (auxDef_6808 M (m i - m₀)), ← complex_exp_lem_19]
    ring
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℂ, ∀ i, w i = a i * complexDef_264 M (d i) (m i) (complexExpDef_14 0) * K0 := by
    refine ⟨exp (-(d₀ * ((0 : ℝ × (auxDef_8359 g → ℝ)).1 : ℂ) * Complex.I)) *
      exp (-(2 * Real.pi * Complex.I * ∑ p, (m₀ p : ℂ) *
        (((0 : ℝ × (auxDef_8359 g → ℝ)).2 p : ℂ) + auxDef_10581 g p * Complex.I) / (M : ℂ) ^ 2)), fun i => ?_⟩
    have := complex_exp_lem_19 M (d i) d₀ (m i) m₀ 0
    rw [aux_eq_lem_8940, mul_one] at this
    simp only [hw]
    rw [← this]
    ring
  have hws : Summable fun i => ‖w i‖ := by
    refine ((hF ⟨complexExpDef_14 0, aux_mem_lem_1447 0⟩).2.mul_right ‖K0‖).congr fun i => ?_
    rw [hK0 i, norm_mul (a i * _)]
  set s := Function.support w with hs
  have aux_sym_9897 : s.Countable := hws.of_norm.countable_support
  have : Countable s := aux_sym_9897.to_subtype
  have hsub : ∀ v, ∑' j : s, w j * φ j v = ∑' i, w i * φ i v := fun v =>
    tsum_subtype_eq_of_support_subset (f := fun i => w i * φ i v) (Function.support_mul_subset_left _ _)
  have hInt : ∀ j : s, Integrable (fun v => w j * φ j v) (volume.restrict B) := fun j =>
    (continuous_const.mul (continuous_lem_120 _ _ _)).continuousOn.integrableOn_compact hBc
  have h_step_5812 : Summable fun j : s => ∫ v in B, ‖w j * φ j v‖ := by
    refine ((hws.subtype s).mul_left (volume.real B)).congr fun j => ?_
    simp [hφ, norm_eq_lem_72, integral_const]
  have hN : ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (auxDef_8359 g)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (auxDef_8359 g)) := by positivity
    exact_mod_cast this.ne'
  have hS : (fun i => if d i = d₀ ∧ m i = m₀ then a i else 0).support ⊆ s := by
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    simp [hs, hw, hi.1.2, aux_lem_30420, hi.2]
  rw [show measureIntegralLinearMapDef M d₀ m₀ F = ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (auxDef_8359 g)) : ℝ) : ℂ)⁻¹ *
      ∫ v in B, complexExpSumDef_3 M d₀ m₀ F v from rfl]
  simp_rw [hint, ← hsub]
  rw [← integral_tsum_of_summable_integral_norm hInt h_step_5812, ← tsum_mul_left,
    ← tsum_subtype_eq_of_support_subset hS]
  refine tsum_congr fun j => ?_
  have hj := integral_complex_eq_lem_15 hM (d j) d₀ (m j) m₀
  rw [← hB] at hj
  rw [integral_const_mul, hφ]
  simp only
  rw [hj]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    simp only [hw, h2, sub_self, aux_lem_30420]
    field_simp
  · simp

theorem AuxNs3064.mem_of_subfield_complex_lem_7 {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : aux_sym_765 g}
    (hF : AuxNs3064 L M F) (d : ℕ) (m : auxDef_8359 g → ℤ) : measureIntegralLinearMapDef M d m F ∈ L := by
  classical
  obtain ⟨J, d', m', a, h_step_4123, hm, hfin, hF'⟩ := hF
  rw [sum_eq_of_complex_norm_lem hM hm hfin hF' d m]
  have aux_sym_6822 := hfin d (aux_sym_5547 m).toNat
  rw [tsum_eq_sum (s := aux_sym_6822.toFinset) fun i hi => ?_]
  · exact Subfield.sum_mem _ fun i _ => by
      split_ifs
      exacts [h_step_4123 i, L.zero_mem]
  · simp only [Set.Finite.mem_toFinset] at hi
    simp only [ite_eq_right_iff, and_imp]
    rintro h1 rfl
    exact absurd ⟨h1.le, Int.self_le_toNat _⟩ hi

theorem AuxNs3064.eq_zero_of_subfield_complex_lem {L : Subfield ℂ} {M : ℕ} (hM : 0 < M)
    {F : aux_sym_765 g} (hF : AuxNs3064 L M F) (d : ℕ) {m : auxDef_8359 g → ℤ} (hm : ¬ AuxNs2141 m) :
    measureIntegralLinearMapDef M d m F = 0 := by
  obtain ⟨J, d', m', a, -, hm', hfin, hF'⟩ := hF
  rw [sum_eq_of_complex_norm_lem hM hm' hfin hF' d m]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  simp only [ite_eq_right_iff, and_imp]
  rintro - rfl
  exact absurd (hm' i) hm

theorem AuxNs3064.norm_of_subfield_complex_lem {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : aux_sym_765 g}
    (hF : AuxNs3064 L M F) (x : aux_sym_1936 g) :
    HasSum (fun q : ℕ × (auxDef_8359 g → ℤ) => measureIntegralLinearMapDef M q.1 q.2 F * complexDef_264 M q.1 q.2 x.1) (F.1 x) ∧
      Summable fun q : ℕ × (auxDef_8359 g → ℤ) => ‖measureIntegralLinearMapDef M q.1 q.2 F * complexDef_264 M q.1 q.2 x.1‖ := by
  classical
  obtain ⟨J, d, m, a, -, hm, hfin, hF'⟩ := hF
  set φ : J → ℕ × (auxDef_8359 g → ℤ) := fun i => (d i, m i) with hφ
  set f : J → ℂ := fun i => a i * complexDef_264 M (d i) (m i) x.1 with hf
  have hsum : Summable fun i => ‖f i‖ := (hF' x).2
  have h_step_23817 : ∀ q : ℕ × (auxDef_8359 g → ℤ),
      ∑' b : φ ⁻¹' {q}, f b = measureIntegralLinearMapDef M q.1 q.2 F * complexDef_264 M q.1 q.2 x.1 := by
    intro q
    have hq : ∀ b : φ ⁻¹' {q}, d b = q.1 ∧ m b = q.2 := fun b => Prod.ext_iff.mp b.2
    calc ∑' b : φ ⁻¹' {q}, f b = ∑' b : φ ⁻¹' {q}, a b * complexDef_264 M q.1 q.2 x.1 :=
          tsum_congr fun b => by
            show a b * complexDef_264 M (d b) (m b) x.1 = _
            rw [(hq b).1, (hq b).2]
      _ = ∑' i, (φ ⁻¹' {q}).indicator (fun i => a i * complexDef_264 M q.1 q.2 x.1) i :=
          tsum_subtype (φ ⁻¹' {q}) (fun i => a i * complexDef_264 M q.1 q.2 x.1)
      _ = ∑' i, (if d i = q.1 ∧ m i = q.2 then a i else 0) * complexDef_264 M q.1 q.2 x.1 := by
          refine tsum_congr fun i => ?_
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, hφ, Prod.ext_iff]
          split_ifs <;> simp
      _ = _ := by rw [sum_eq_of_complex_norm_lem hM hm hfin hF' q.1 q.2, tsum_mul_right]
  have h1 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, f b) (F.1 x) := (hF' x).1.tsum_fiberwise φ
  have h2 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, ‖f b‖) (∑' i, ‖f i‖) := hsum.hasSum.tsum_fiberwise φ
  refine ⟨by simpa only [h_step_23817] using h1, ?_⟩
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) h2.summable
  rw [← h_step_23817 q]
  exact norm_tsum_le_tsum_norm (hsum.subtype _)

theorem AuxNs3064.aux_eq_zero_lem_725 {M : ℕ} (hM : 0 < M) {F : aux_sym_765 g} (hF : AuxNs3064 ⊤ M F)
    (h : ∀ d m, measureIntegralLinearMapDef M d m F = 0) : F = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := (hF.norm_of_subfield_complex_lem hM x).1
  simp only [h, zero_mul] at hx
  rw [hx.unique hasSum_zero]
  rfl

end aux_sym_5167.aux_sym_6953
