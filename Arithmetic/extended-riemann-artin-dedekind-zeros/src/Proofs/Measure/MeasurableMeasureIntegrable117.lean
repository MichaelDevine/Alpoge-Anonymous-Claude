module

public import Proofs.Measure.MeasurableMeasureIntegrableEqZero8

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.Flat
open aux_sym_10020
open AuxStruct315 (aux_eq_lem_1841)
variable {L : Type*} [aux_sym_7861 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : aux_sym_6440 L} {A B : Set Ω} {S T : L}

private theorem aux_lem_13353 (hx : Φ.Rep f x) : Integrable (fun ω => f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem aux_lem_509 (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω => f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem aux_sym_9005 (hx : Φ.Rep f x) : aux_sym_2804 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← aux_sym_2604, Φ.aux_sym_4277 hx hx]; simp only [sq]

theorem aux_sym_4449 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [dist_lem, aux_sym_9005 hx, aux_sym_9005 hy, Φ.aux_sym_4277 hx hy, ← integral_add (aux_lem_13353 hx) (aux_lem_13353 hy),
    ← integral_const_mul, ← integral_sub (f := fun ω => f ω ^ 2 + g ω ^ 2)
    ((aux_lem_13353 hx).add (aux_lem_13353 hy)) ((aux_lem_509 hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem aux_lem_392 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using aux_sym_4449 hx hy

theorem aux_sym_256 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => (0 : ℝ)) measurable_const MemLp.zero'
  have : aux_sym_2804 x ^ 2 = 0 := by simpa using aux_sym_9005 hx
  rwa [aux_iff_lem_479.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem aux_eq_lem_9729 (Φ : Flat L ν) : ν.real univ = aux_sym_127 L := by
  have h := aux_eq_lem_8542 (0 : aux_sym_6440 L)
  rw [Φ.law (aux_sym_256 Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem aux_lem_33439 (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← aux_eq_lem_3850, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.aux_sym_8596 hx) measurableSet_Ici]

theorem integral_eq_lem_42 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.aux_decl_3 = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.aux_sym_8596 hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_lem_68 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.aux_decl_3 ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.aux_sym_8596 hx).aemeasurable

structure aux_sym_9184 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  aux_sym_8596 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (aux_sym_294 S)

theorem aux_sym_9184.aux_sym_4277 (hS : Φ.aux_sym_9184 A S) (hx : Φ.Rep f x) : aux_sym_6129 (aux_sym_294 S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.aux_sym_4277 hS.rep hx, ← integral_indicator hS.aux_sym_8596]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem aux_sym_9184.aux_eq_lem_196 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← aux_eq_lem_4130, Φ.aux_sym_4277 hS.rep hT.rep, ← integral_indicator_one (hS.aux_sym_8596.inter hT.aux_sym_8596)]
  rw [inter_indicator_one]; rfl

theorem aux_sym_9184.aux_lem_611 (hS : Φ.aux_sym_9184 A S) : val S = ν.real A := by
  simpa using hS.aux_eq_lem_196 hS

theorem aux_sym_9184.mono (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| aux_eq_lem_1841 inf_le_left <| le_of_eq <| by
    rw [hS.aux_eq_lem_196 hT, inter_eq_left.2 h, hS.aux_lem_611]

variable [IsFiniteMeasure ν]
theorem aux_lem_13146 (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.aux_sym_9184 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a => by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = aux_sym_294 (x.step 1) := by
    ext a
    have aux_sym_6589 := aux_lem_33439 hx a
    rw [pre] at aux_sym_6589
    rw [aux_sym_4019]
    split_ifs at aux_sym_6589 ⊢ with h0 h1
    · exact aux_eq_lem_1841 le_top (by rw [aux_sym_6589, aux_eq_lem_9729 Φ]; rfl)
    · refine (aux_eq_lem_1841 (x.anti h1) ?_).symm
      rw [aux_sym_6589, aux_lem_33439 hx 1, pre]; norm_num
    · exact (aux_eq_lem_1841 bot_le (by simp [aux_sym_6589, aux_sym_7861.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem aux_sym_9184.aux_decl_208 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) : Φ.aux_sym_9184 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := aux_lem_13146 Φ (hS.aux_sym_8596.inter hT.aux_sym_8596)
  have hle : U ≤ S ⊓ T := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact aux_eq_lem_1841 hle (le_of_eq (by rw [hS.aux_eq_lem_196 hT, hU.aux_lem_611])) ▸ hU

theorem aux_sym_9184.aux_decl_213 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) : Φ.aux_sym_9184 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := aux_lem_13146 Φ (hS.aux_sym_8596.union hT.aux_sym_8596)
  have hle : S ⊔ T ≤ U := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have aux_sym_6589 : val U ≤ val (S ⊔ T) := by
    linarith [AuxStruct315.aux_sym_4634 S T, measureReal_union_add_inter (μ := ν) (s := A) hT.aux_sym_8596,
      hS.aux_eq_lem_196 hT, hS.aux_lem_611, hT.aux_lem_611, hU.aux_lem_611]
  exact (aux_eq_lem_1841 hle aux_sym_6589).symm ▸ hU

private theorem aux_eq_lem_6132 (x : aux_sym_6440 L) : aux_decl_825 x x = x.aux_decl_3.map fun t => (t, t) := by
  refine (eq_of_measure_lem_10 (μ := x.aux_decl_3.map fun t => (t, t)) x x fun a b => ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, aux_eq_lem_3850]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem integral_eq_lem_5 (hx : Φ.Rep f x) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ => if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have aux_sym_3668 : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [integral_le_lem_12, aux_eq_lem_6132, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    aux_sym_3668.aestronglyMeasurable]
  dsimp only
  rw [integral_eq_lem_42 hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.aux_sym_8596 hx))]
  congr 1

theorem aux_lem_13132 (hx : Φ.Rep f x) (a : ℝ) : Φ.aux_sym_9184 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := aux_lem_13146 Φ (measurableSet_Ici.preimage (Φ.aux_sym_8596 hx))
  have hvU : val U = val (x.step a) := by rw [hU.aux_lem_611, aux_lem_33439 hx]
  have hip := sub_eq_zero.2 ((integral_eq_lem_5 hx a).trans (hU.aux_sym_4277 hx).symm)
  rw [integral_le_lem_47, integral_le_lem_47,
    ← integral_sub (integrable_le_lem_2 _ x) (integrable_le_lem_2 _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b => by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact aux_sym_5520 inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact aux_sym_5520 inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((integrable_le_lem_2 _ x).sub (integrable_le_lem_2 _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    have aux_sym_8036 : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, h_step_21322⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at h_step_21322
      linarith
    exact (inf_eq_left.1 (aux_eq_lem_1841 inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact aux_eq_lem_1841 hle hvU.ge ▸ hU

theorem aux_eq_lem_7996 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : aux_decl_825 x y = ν.map fun ω => (f ω, g ω) := by
  refine eq_of_measure_lem_10 x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply ((Φ.aux_sym_8596 hx).prodMk (Φ.aux_sym_8596 hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (aux_lem_13132 hx a).aux_eq_lem_196 (aux_lem_13132 hy b)]

theorem integral_eq_zero_of_measurable_integrable_lem (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ aux_sym_6129 (aux_sym_294 (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ aux_sym_6129 (aux_sym_294 (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, aux_sym_6129 (aux_sym_294 (y.step a)) x = 0) (h_step_18726 : ∀ b, aux_sym_6129 (aux_sym_294 (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (aux_sym_3811 : Integrable (fun ω => f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine integral_eq_zero_of_measurable_measure_lem (G := fun ω => (g ω, h ω)) (Φ.aux_sym_8596 hx) hf
    ((Φ.aux_sym_8596 hy).prodMk (Φ.aux_sym_8596 hz)) (fun a b => ?_) hF aux_sym_3811
  have hA := aux_lem_13132 hy a
  have hB := aux_lem_13132 hz b
  have key : aux_sym_6129 (aux_sym_294 (y.step a ⊔ z.step b)) x + aux_sym_6129 (aux_sym_294 (y.step a ⊓ z.step b)) x
      = aux_sym_6129 (aux_sym_294 (y.step a)) x + aux_sym_6129 (aux_sym_294 (z.step b)) x := by
    rw [(hA.aux_decl_213 hB).aux_sym_4277 hx, (hA.aux_decl_208 hB).aux_sym_4277 hx, hA.aux_sym_4277 hx, hB.aux_sym_4277 hx,
      ← integral_indicator (hA.aux_sym_8596.union hB.aux_sym_8596), ← integral_indicator (hA.aux_sym_8596.inter hB.aux_sym_8596),
      ← integral_indicator hA.aux_sym_8596, ← integral_indicator hB.aux_sym_8596,
      ← integral_add (hf.indicator (hA.aux_sym_8596.union hB.aux_sym_8596)) (hf.indicator (hA.aux_sym_8596.inter hB.aux_sym_8596)),
      ← integral_add (hf.indicator hA.aux_sym_8596) (hf.indicator hB.aux_sym_8596)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.aux_decl_208 hB).aux_sym_4277 hx]
  linarith [inf a b, sup a b, hy0 a, h_step_18726 b]

theorem integral_eq_lem_112 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) :
    integralDef_10 x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.aux_sym_8596 hx).prodMk (Φ.aux_sym_8596 hy)
  rw [integralDef_10, aux_eq_lem_7996 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem eq_of_nnreal_lem_544 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) :
    integralDef_10 (c • x) y a = c ^ 2 * integralDef_10 x y a := by
  rw [integral_eq_lem_112 (Φ.smul c hx) hy, integral_eq_lem_112 hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

theorem aux_eq_lem_1916 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    integralDef_10 (x ⊞₂ y) z a = integralDef_10 x z a + integralDef_10 y z a := by
  rw [integral_eq_lem_112 (Φ.add hx hy) hz, integral_eq_lem_112 hx hz, integral_eq_lem_112 hy hz]
  simp only [add_sq', mul_assoc]
  have aux_sym_7635 := (aux_lem_13353 hx).restrict (s := h ⁻¹' Ici a)
  have aux_sym_4725 := (aux_lem_13353 hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (aux_sym_7635.add aux_sym_4725)
    (((aux_lem_509 hx hy).restrict).const_mul 2), integral_add aux_sym_7635 aux_sym_4725, integral_const_mul, h0,
    mul_zero, add_zero]

theorem dist_le_lem_13 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(integralDef_10 x z a) - √(integralDef_10 y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.aux_sym_8596 hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.aux_sym_8596 hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.aux_sym_8596 hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : aux_sym_6440 L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      integralDef_10 w z a = aux_sym_2804 w' ^ 2 := fun hw hw' => by
    rw [integral_eq_lem_112 hw hz, aux_sym_9005 hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [aux_sym_4449 hx' hy', aux_sym_4449 hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (aux_sym_6881 _), Real.sqrt_sq (aux_sym_6881 _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

theorem integral_eq_of_measurable_integrable_lem_2 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ}
    (hc : ∀ a, integralDef_10 x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω => F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have aux_sym_6589 : ∀ a, val (y.step a) = 0 := fun a => le_antisymm
      (by nlinarith [aux_sym_10201 (y.step a), aux_le_lem_4849 x y a, hc a]) (aux_sym_10201 _)
    have r := aux_eq_lem_9729 Φ
    rw [← (by simpa [aux_sym_6589] using tendsto_nhds_lem_126 y : 0 = aux_sym_127 L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.aux_sym_8596 hy
    have fin : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)) :=
      isFiniteMeasure_withDensity (aux_lem_13353 hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a => ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (aux_lem_13353 hx).integrableOn
          (Eventually.of_forall fun ω => sq_nonneg (f ω)), ← integral_eq_lem_112 hx hy, hc a, aux_lem_33439 hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.aux_sym_8596 hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

end aux_sym_4249.aux_sym_6440.Flat
