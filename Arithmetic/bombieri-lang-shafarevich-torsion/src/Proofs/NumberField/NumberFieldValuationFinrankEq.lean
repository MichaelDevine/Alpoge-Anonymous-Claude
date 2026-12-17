import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.NumberField.NumberFieldPlaceFinrank19
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace20

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace aux_sym_8266.G.NumberFieldValuationNs7

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem eq_of_nnreal_lem_549 {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem eq_of_nnreal_lem_483 {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section h_step_43932

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem ideal_alg_hom_lt_lem (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.numberFieldDef_19 w (algebraMap E F x) =
      Core.numberFieldDef_19 v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have h_step_45970 : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      h_step_45970 ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [eq_of_nnreal_lem_549 h_step_45970 _ hbf]
    exact eq_of_nnreal_lem_483 (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end h_step_43932


theorem log_eq_of_nnreal_lem {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def valuationLogDef {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem log_eq_of_valuation_lem {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : valuationLogDef v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [valuationLogDef, hx]

theorem eq_of_valuation_lem_340 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : valuationLogDef v x = ⊤ := by
  simp [valuationLogDef, hx]

def aux_sym_3120 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (valuationLogDef v) (eq_of_valuation_lem_340 v rfl) (by simp [valuationLogDef])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [eq_of_valuation_lem_340]
      by_cases hy : y = 0
      · subst hy; simp [eq_of_valuation_lem_340]
      by_cases hxy : x + y = 0
      · rw [eq_of_valuation_lem_340 v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have h_step_17313 : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [log_eq_of_valuation_lem v hx, log_eq_of_valuation_lem v hy, log_eq_of_valuation_lem v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log h_step_17313 hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log h_step_17313 hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [eq_of_valuation_lem_340]
      by_cases hy : y = 0
      · subst hy; simp [eq_of_valuation_lem_340]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [log_eq_of_valuation_lem v hx, log_eq_of_valuation_lem v hy, log_eq_of_valuation_lem v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem eq_of_valuation_lem_349 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    aux_sym_3120 v x = valuationLogDef v x := rfl

section h_step_26335

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem alg_hom_iff_lem_63 (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.numberFieldDef_19 v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem of_alg_hom_lem_104 (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.numberFieldDef_19 w (algebraMap E F x) = Core.numberFieldDef_19 v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← alg_hom_iff_lem_63 v r, ← alg_hom_iff_lem_63 w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem ideal_eq_lem_13 (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : aux_sym_3120 (v.valuation E) x = (k : WithTop ℤ)) :
    Core.numberFieldDef_19 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [eq_of_valuation_lem_349, show valuationLogDef (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [eq_of_valuation_lem_349, log_eq_of_valuation_lem _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, log_eq_of_nnreal_lem _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end h_step_26335

end

end aux_sym_8266.G.NumberFieldValuationNs7

namespace aux_sym_8266.G

open NumberField IsDedekindDomain

theorem aux_lem_29042 : AuxNs632 := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let aux_sym_6643 : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver aux_sym_6643.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := NumberFieldValuationNs7.ideal_alg_hom_lt_lem aux_sym_6643 w
  exact ⟨aux_sym_6643, _, hc, hx⟩

theorem aux_lem_11276 : AuxNs6258 := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, h_step_53634⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := h_step_53634
  obtain ⟨hc, -, hx⟩ := NumberFieldValuationNs7.ideal_alg_hom_lt_lem v w
  exact ⟨w, _, hc, hx⟩

theorem aux_lem_18829 : numberFieldIdealRingHomDef_3 := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := NumberFieldValuationNs7.of_alg_hom_lem_104 v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨NumberFieldValuationNs7.aux_sym_3120 (v.valuation E), NumberFieldValuationNs7.aux_sym_3120 (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    NumberFieldValuationNs7.ideal_eq_lem_13 v, NumberFieldValuationNs7.ideal_eq_lem_13 w⟩
  rw [NumberFieldValuationNs7.eq_of_valuation_lem_349, NumberFieldValuationNs7.eq_of_valuation_lem_349]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, NumberFieldValuationNs7.eq_of_valuation_lem_340 _ rfl, NumberFieldValuationNs7.eq_of_valuation_lem_340 _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have h_step_46656 : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [NumberFieldValuationNs7.log_eq_of_valuation_lem _ hx, NumberFieldValuationNs7.log_eq_of_valuation_lem _ h_step_46656]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end aux_sym_8266.G

namespace aux_sym_8266.G

open NumberField IsDedekindDomain

theorem aux_lem_3061 : numberFieldFinrankRingHomDef_30 := by
  classical
  intro E F _ _ _ _ φ t aux_sym_9449 aux_sym_799
  have h_step_14707 : φ t ≠ 0 := (map_ne_zero φ).mpr aux_sym_9449
  have h_step_21573 : φ t ≠ 1 := fun h => aux_sym_799 (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, aux_sym_999, hSE, hE⟩ := aux_lem_21193 E t aux_sym_9449 aux_sym_799
  obtain ⟨-, aux_sym_4033, h_step_2522, hF⟩ := aux_lem_21193 F (φ t) h_step_14707 h_step_21573
  have h_step_9963 : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have h_step_23571 : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ h_step_9963, mul_div_cancel₀ _ h_step_23571]
  letI : Algebra E F := φ.toAlgebra
  have aux_sym_10764 : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, h_step_53634⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, h_step_53634⟩
  choose up aux_sym_10764 using aux_sym_10764
  have inj : Function.Injective up := by
    intro v v' h_step_51869
    have h1 := (aux_sym_10764 v).over
    have h2 := (aux_sym_10764 v').over
    rw [h_step_51869] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have h_step_3460 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.numberFieldDef_19 u x = 1 := fun u x => ((aux_lem_30495 _ u).1 x).symm
  calc ∑ v ∈ aux_sym_999, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ aux_sym_999, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := aux_sym_10764 v
        obtain ⟨hc, hNN, -⟩ := NumberFieldValuationNs7.ideal_alg_hom_lt_lem v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ aux_sym_999.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ aux_sym_4033, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_image.mp hw
          haveI := aux_sym_10764 v
          obtain ⟨hc, -, hx⟩ := NumberFieldValuationNs7.ideal_alg_hom_lt_lem v (up v)
          have h_step_21078 := (hSE v).mp aux_sym_6589
          refine (h_step_2522 (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, h_step_3460, h_step_3460, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact h_step_21078
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end aux_sym_8266.G
