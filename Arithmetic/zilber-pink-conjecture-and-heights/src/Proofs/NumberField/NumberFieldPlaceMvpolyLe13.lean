import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs5647

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

lemma aux_le_lem_5740 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.numberFieldDef_19 w x ≤ 1 := by
  have h1 : Core.numberFieldDef_19 w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma aux_eq_lem_8146 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldDef_19 w (a * b) = Core.numberFieldDef_19 w a * Core.numberFieldDef_19 w b := AbsoluteValue.map_mul _ _ _

lemma aux_eq_lem_1386 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.numberFieldDef_19 w (a ^ n) = Core.numberFieldDef_19 w a ^ n := AbsoluteValue.map_pow _ _ _

lemma aeval_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.numberFieldDef_19 w (ξ i) ≤ 1) (P : aux_sym_703) : Core.numberFieldDef_19 w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, aux_eq_lem_8146]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma sum_le_of_finset_lem_115 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.numberFieldDef_19 w (g i) ≤ B) :
    Core.numberFieldDef_19 w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma finrank_log_le_of_number_field_lem_36 {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (aux_sym_1930 : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have h_step_8984 : (n0 : F) ≠ 0 := by exact_mod_cast aux_sym_1930
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr h_step_8984; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (aux_sym_8266.G.IntermediateFieldNumberFieldNs39.le_of_place_lem_70 v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have aux_sym_6822 : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport h_step_8984).inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    aux_sym_8266.G.IntermediateFieldNumberFieldNs39.prod_le_lem_44 (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) aux_sym_6822
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v aux_sym_6589 => by simp [hf, aux_sym_6589])
    · intro v aux_sym_6589
      by_contra h
      rw [Finset.mem_coe] at h
      exact aux_sym_6589 (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, aux_sym_8266.G.IntermediateFieldNumberFieldNs39.place_finrank_eq_lem_14 n0 aux_sym_1930, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end aux_sym_8266.X.AuxNs5647

namespace aux_sym_8266.X

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

theorem aux_lem_3092 : numberFieldPolyFinrankDef_5 := by
  intro F _ _ S ξ t N n0 aux_sym_1930 aux_sym_6804 hS
  classical
  have h_step_8984 : (n0 : F) ≠ 0 := by exact_mod_cast aux_sym_1930
  have key : ∀ w ∈ S, Core.numberFieldDef_19 w (n0 : F) ≤ Core.numberFieldDef_19 w t := by
    intro w hw
    obtain ⟨hξ, aux_sym_799, h_step_41961⟩ := hS w hw
    have h_step_26704 : ∀ i, Core.numberFieldDef_19 w (ξ i) ≤ 1 := fun i => AuxNs5647.aux_le_lem_5740 w _ (hξ i)
    have aux_sym_8921 : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' aux_sym_8921, Finset.sum_range_succ'] at h_step_41961
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, aux_sym_6804, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at h_step_41961
    have h_step_31068 : Core.numberFieldDef_19 w R ≤ Core.numberFieldDef_19 w t := by
      apply AuxNs5647.sum_le_of_finset_lem_115 w _ _ _ (by positivity)
      intro i _
      rw [AuxNs5647.aux_eq_lem_8146, AuxNs5647.aux_eq_lem_1386, Polynomial.coeff_map]
      have ha : Core.numberFieldDef_19 w (ev ξ (N.coeff (i + 1))) ≤ 1 := AuxNs5647.aeval_le_of_number_field_lem w ξ h_step_26704 _
      have htp : Core.numberFieldDef_19 w t ^ (i + 1) ≤ Core.numberFieldDef_19 w t := by
        calc Core.numberFieldDef_19 w t ^ (i + 1) ≤ Core.numberFieldDef_19 w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) aux_sym_799.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.numberFieldDef_19 w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le h_step_41961 ?_)
    rw [AbsoluteValue.map_neg]; exact h_step_31068
  have step : ∀ w ∈ S, Real.log (Core.numberFieldDef_19 w t)⁻¹ ≤ Real.log (Core.numberFieldDef_19 w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.numberFieldDef_19 w (n0 : F) := AbsoluteValue.pos _ h_step_8984
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := AuxNs5647.finrank_log_le_of_number_field_lem_36 _ n0 aux_sym_1930
    _ = _ := mul_comm _ _

end aux_sym_8266.X
