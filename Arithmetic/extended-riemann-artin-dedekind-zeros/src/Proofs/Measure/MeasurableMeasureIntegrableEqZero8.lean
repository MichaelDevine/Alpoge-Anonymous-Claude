module

public import Proofs.Measure.MeasureFilterEnnrealLe6
public import Proofs.Measure.MeasurableMeasureIntegrable148

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

theorem integral_eq_zero_of_measurable_measure_lem {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (aux_sym_3811 : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine aux_sym_6440.eq_of_measure_lem_8 fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF aux_sym_3811, eq, sub_self]

namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

private theorem eq_zero_of_measure_tendsto_lem_2 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra aux_sym_8036
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds aux_sym_8036))
  have h_step_30039 : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h_step_30039
  linarith [mem_Iio.1 hl]

theorem aux_eq_zero_lem_2171 {x y : aux_sym_6440 L} (hx : x.aux_sym_181 = 0)
    (h : ∀ a, 0 ≤ aux_sym_6129 (aux_sym_294 (y.step a)) x) (h0 : aux_sym_6129 y x = 0)
    (a : ℝ) : aux_sym_6129 (aux_sym_294 (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => aux_sym_6129 (aux_sym_294 (y.step b)) x
  have hg : (fun b => aux_sym_6129 (aux_sym_294 (y.step b)) x - if b ≤ 0 then x.aux_sym_181 else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ integrable_le_lem_5 y x
  have hint : ∫ b, g b = 0 := by rw [← h0, integral_lem_11 y x, hg]
  refine eq_zero_of_measure_tendsto_lem_2 ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((continuous_lem_125.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (tendsto_nhds_lem_208 y a)

theorem eq_of_nnreal_lem_522 (c : ℝ≥0) (x : aux_sym_6440 L) : (c • x).aux_decl_3 = x.aux_decl_3.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (aux_eq_lem_9475 (c • x) (μ := x.aux_decl_3.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_8603]
    by_cases ha : a ≤ 0 <;> simp [ha, aux_eq_lem_8542, aux_sym_127, aux_sym_7861.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, aux_eq_lem_3850, aux_sym_10291 hc]

theorem prod_eq_lem_18 {x y : aux_sym_6440 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    aux_decl_825 x y = x.aux_decl_3.prod y.aux_decl_3 := by
  refine (eq_of_measure_lem_10 x y (μ := x.aux_decl_3.prod y.aux_decl_3) fun a b => ?_)
  rw [measureReal_prod_prod, aux_eq_lem_3850, aux_eq_lem_3850, h]

def integralDef_10 (x y : aux_sym_6440 L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂aux_decl_825 x y

theorem aux_le_lem_4849 (x y : aux_sym_6440 L) (a : ℝ) : 0 ≤ integralDef_10 x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem aux_le_lem_9981 (x y : aux_sym_6440 L) (a : ℝ) : integralDef_10 x y a ≤ aux_sym_2804 x ^ 2 := by
  rw [integral_eq_lem_94, ← aux_eq_lem_11641 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (aux_lem_11108 x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

theorem aux_eq_lem_11372 {x y : aux_sym_6440 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : integralDef_10 x y a = val (y.step a) * aux_sym_2804 x ^ 2 := by
  rw [integralDef_10, prod_eq_lem_18 h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, aux_eq_lem_3850, integral_eq_lem_94,
    smul_eq_mul]

structure Flat (L : Type*) [aux_sym_7861 L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → aux_sym_6440 L → Prop
  aux_sym_8596 : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  aux_sym_4277 : ∀ {f g x y}, Rep f x → Rep g y → aux_sym_6129 x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.aux_decl_3 = ν.map f

theorem AuxNs3561.aux_lem_3230 {J : Type} [Fintype J] {x x' : J → aux_sym_6440 L} (h : AuxNs3561 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, aux_sym_5807, iso, aux_sym_1264, aux_sym_2955, h_step_40667, h_step_25479, -⟩ := h.aux_lem_16527
  have aux_sym_6046 : aux_sym_5807 0 = 0 := by simpa using aux_sym_2955 0 0
  have h_step_2674 : ∀ F, aux_sym_2804 (aux_sym_5807 F) = ‖F‖ := fun F => by
    rw [aux_sym_10020.aux_sym_2804, ← aux_sym_6046, iso.dist_eq, dist_zero_right]
  have aux_sym_8375 : ∀ F G : Lp ℝ 2 ν, aux_sym_6129 (aux_sym_5807 F) (aux_sym_5807 G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [aux_sym_10020.aux_sym_6129, h_step_2674, h_step_2674, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, aux_sym_5807 (hf.toLp f) = z
      aux_sym_8596 := fun hz => hz.1
      memLp := fun hz => hz.2.1
      ex := fun aux_sym_2417 hf => ⟨_, aux_sym_2417, hf, rfl⟩
      add := ?_
      smul := ?_
      aux_sym_4277 := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨aux_sym_2417, hf, rfl⟩ ⟨aux_sym_9945, hg, rfl⟩
    refine ⟨aux_sym_2417.add aux_sym_9945, hf.add hg, ?_⟩
    rw [← aux_sym_1264, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨aux_sym_2417, hf, rfl⟩
    refine ⟨measurable_const.mul aux_sym_2417, hf.const_mul _, ?_⟩
    rw [← aux_sym_2955, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [aux_sym_8375]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [h_step_25479]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := h_step_40667 j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end aux_sym_6440
end aux_sym_4249
