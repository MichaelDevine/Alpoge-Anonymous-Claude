module

public import Proofs.Measure.MeasureFilterEnnrealLe2
public import Proofs.Measure.MeasurableMeasureIntegrable43

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

theorem integral_eq_zero_of_measurable_measure_lem {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (aux_sym_3811 : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let part : (Ω → ℝ) → Measure (ℝ × ℝ) := fun u => (ν.withDensity fun ω => (u ω).toNNReal).map G
  have aux_sym_7123 : ∀ u, Measurable u → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      ∫ p, F p ∂part u = ∫ ω, max (u ω) 0 * F (G ω) ∂ν := fun u hu F hF => by
    rw [integral_map hG.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_smul hu.real_toNNReal]
    rfl
  have split : ∀ F : ℝ × ℝ → ℝ, Measurable F → Integrable (fun ω => f ω * F (G ω)) ν →
      ∫ ω, f ω * F (G ω) ∂ν = ∫ p, F p ∂part f - ∫ p, F p ∂part (-f) := fun F hF hi => by
    have dom : ∀ u : Ω → ℝ, Measurable u → (∀ ω, |u ω| = |f ω|) →
        Integrable (fun ω => max (u ω) 0 * F (G ω)) ν := fun u hu e =>
      hi.mono ((hu.max measurable_const).mul (hF.comp hG)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f ω), ← e]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _))
    rw [aux_sym_7123 f hf F hF, aux_sym_7123 (-f) hf.neg F hF,
      ← integral_sub (dom f hf fun _ => rfl) (dom (-f) hf.neg fun _ => abs_neg _)]
    simp only [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have fin : ∀ u, Integrable u ν → IsFiniteMeasure (part u) := fun u hu =>
    have : IsFiniteMeasure (ν.withDensity fun ω => (u ω).toNNReal) := isFiniteMeasure_withDensity_ofReal hu.2
    inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  have := fin f int
  have := fin (-f) int.neg
  have eq : part f = part (-f) := aux_sym_6440.eq_of_measure_lem_8 fun a b => by
    have hs : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : ∀ ω, f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω) = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f ω := fun ω => by
      by_cases hω : G ω ∈ Ici a ×ˢ Ici b
      · rw [indicator_of_mem hω, indicator_of_mem (mem_preimage.2 hω), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt mem_preimage.1 hω), mul_zero]
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_one.indicator hs)
      (by simpa only [e] using int.indicator (hG hs))
    simp only [e] at this
    rw [integral_indicator (hG hs), h, integral_indicator_one hs, integral_indicator_one hs] at this
    linarith
  rw [split F hF aux_sym_3811, eq, sub_self]

namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

private theorem eq_zero_of_measure_tendsto_lem {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! aux_sym_8036
  have := measure_mono_null (s := Ioo l a) (fun b hb => aux_sym_8036 b hb) ae
  simp [hl.not_ge] at this

theorem aux_eq_zero_lem_2171 {x y : aux_sym_6440 L} (hx : x.aux_sym_181 = 0) (h : ∀ a, 0 ≤ aux_sym_6129 (aux_sym_294 (y.step a)) x) (h0 : aux_sym_6129 y x = 0)
    (a : ℝ) : aux_sym_6129 (aux_sym_294 (y.step a)) x = 0 := by
  have int := integrable_le_lem_5 y x
  rw [integral_lem_11] at h0
  simp only [hx, ite_self, sub_zero] at int h0
  exact eq_zero_of_measure_tendsto_lem ((integral_eq_zero_iff_of_nonneg h int).1 h0)
    (((continuous_lem_125.comp (Continuous.prodMk_left x)).tendsto _).comp (tendsto_nhds_lem_208 y a))

theorem eq_of_nnreal_lem_522 (c : ℝ≥0) (x : aux_sym_6440 L) : (c • x).aux_decl_3 = x.aux_decl_3.map fun t : ℝ => c * t :=
  aux_eq_lem_9475 _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_8603]
      split_ifs with h
      · rw [eq_univ_of_forall (s := _ ⁻¹' Ici a) fun t => by simpa using h, aux_eq_lem_8542, aux_sym_127]
      · rw [eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun t => by simpa using h, measureReal_empty, aux_sym_7861.val_bot]
    · rw [aux_sym_10291 hc, ← aux_eq_lem_3850, preimage_const_mul_Ici₀ _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]

theorem prod_eq_lem_18 {x y : aux_sym_6440 L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    aux_decl_825 x y = x.aux_decl_3.prod y.aux_decl_3 :=
  eq_of_measure_lem_10 _ _ fun a b => by rw [measureReal_prod_prod, aux_eq_lem_3850, aux_eq_lem_3850, h]

def integralDef_10 (x y : aux_sym_6440 L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂aux_decl_825 x y

theorem aux_le_lem_4849 (x y : aux_sym_6440 L) (a : ℝ) : 0 ≤ integralDef_10 x y a := integral_nonneg fun _ => sq_nonneg _

theorem aux_le_lem_9981 (x y : aux_sym_6440 L) (a : ℝ) : integralDef_10 x y a ≤ aux_sym_2804 x ^ 2 := by
  rw [integral_eq_lem_94, ← aux_eq_lem_11641 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (aux_lem_11108 x y).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

theorem aux_eq_lem_11372 {x y : aux_sym_6440 L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : integralDef_10 x y a = val (y.step a) * aux_sym_2804 x ^ 2 := by
  have := setIntegral_prod_mul (μ := x.aux_decl_3) (ν := y.aux_decl_3) (fun s : ℝ => s ^ 2) (fun _ : ℝ => (1 : ℝ)) univ (Ici a)
  simp only [mul_one, setIntegral_univ, setIntegral_const, smul_eq_mul] at this
  rw [integralDef_10, prod_eq_lem_18 h, this, aux_eq_lem_3850, integral_eq_lem_94, mul_comm]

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
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν), ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, aux_sym_5807, iso, add, smul, coord, law, -⟩ := h.aux_lem_16527
  have zero : aux_sym_5807 0 = 0 := by simpa using smul 0 0
  have aux_sym_8375 : ∀ f g, aux_sym_6129 (aux_sym_5807 f) (aux_sym_5807 g) = ∫ ω, f ω * g ω ∂ν := fun f g => by
    have : aux_sym_6129 (aux_sym_5807 f) (aux_sym_5807 g) = inner ℝ g f := by
      rw [aux_sym_6129, aux_sym_2804, aux_sym_2804, ← zero, iso.dist_eq, iso.dist_eq, iso.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [this, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨ν, fin, ⟨fun f y => Measurable f ∧ ∃ F : Lp ℝ 2 ν, F =ᵐ[ν] f ∧ aux_sym_5807 F = y, fun h => h.1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun j => ⟨measurable_pi_apply j, (coord j).imp fun F hF => ⟨hF.1, hF.2.1⟩⟩⟩
  · rintro f _ ⟨-, F, e, rfl⟩
    exact (Lp.memLp F).ae_eq e
  · exact fun hf h2 => ⟨_, hf, h2.toLp _, h2.coeFn_toLp, rfl⟩
  · rintro f g _ _ ⟨hf, F, e, rfl⟩ ⟨hg, G, e', rfl⟩
    exact ⟨hf.add hg, F + G, (Lp.coeFn_add F G).trans (e.add e'), add F G⟩
  · rintro c f _ ⟨hf, F, e, rfl⟩
    exact ⟨hf.const_mul _, (c : ℝ) • F, (Lp.coeFn_smul _ F).trans (e.const_smul (c : ℝ)), smul c F⟩
  · rintro f g _ _ ⟨-, F, e, rfl⟩ ⟨-, G, e', rfl⟩
    exact (aux_sym_8375 F G).trans (integral_congr_ae (e.mul e'))
  · rintro f _ ⟨-, F, e, rfl⟩
    rw [law, Measure.map_congr e]

end aux_sym_6440
end aux_sym_4249
