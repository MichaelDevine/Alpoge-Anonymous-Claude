import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs6864

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def complexDef_43 (θ : AuxStruct22 n → ℂ) (j k : Fin n) (z : AuxStruct22 n) : AuxStruct22 n :=
  conj (aux_sym_1609 θ z (aux_decl_1015 j)) • aux_decl_1015 k - conj (aux_sym_1609 θ z (aux_decl_1015 k)) • aux_decl_1015 j

lemma eq_of_complex_lem_662 (w : AuxStruct22 n) (θ : AuxStruct22 n → ℂ) (j k : Fin n) (z : AuxStruct22 n) :
    aux_sym_352 w (complexDef_43 θ j k z) = w k * aux_sym_1609 θ z (aux_decl_1015 j) - w j * aux_sym_1609 θ z (aux_decl_1015 k) := by
  simp [aux_sym_352, complexDef_43, aux_decl_1015, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    apply_ite (starRingEnd ℂ), mul_ite]

def aux_sym_4849 (C : AuxNs2555 Y n) : Set (Y → AuxStruct22 n) :=
  {t | ∃ (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Y) (θ : AuxStruct22 n → ℂ) (j k : Fin n),
    C.auxDef_2664 O σ ∧ auxDef_8083 O θ ∧ t = C.lift O σ (complexDef_43 θ j k)}

lemma integral_eq_lem_11 (C : AuxNs2555 Y n) (hG : C.aux_sym_8606) (hm : C.MeasurableMeasureIntegralStruct) (hg : C.aux_decl_610) {O : Set (AuxStruct22 n)}
    {σ : AuxStruct22 n → Y} (hs : C.auxDef_2664 O σ) (f : AuxStruct22 n → AuxStruct22 n) (w : Y → AuxStruct22 n) :
    ∫ x, aux_sym_352 (w x) (C.lift O σ f x) ∂C.μ = ∫ y in O, aux_sym_352 (w (σ y)) (f y) := by
  have := hG.borel
  have hmeas : MeasurableSet (σ '' O) := (hg.aux_sym_8886 O σ hs).1.measurableSet
  have h_step_55675 : (fun x => aux_sym_352 (w x) (C.lift O σ f x)) =
      (σ '' O).indicator (fun x => aux_sym_352 (w x) (f (C.p x))) := by
    funext x
    by_cases hx : x ∈ σ '' O
    · simp [AuxNs2555.lift, Set.indicator_of_mem hx]
    · simp [AuxNs2555.lift, Set.indicator_of_notMem hx, aux_sym_352]
  rw [h_step_55675, integral_indicator hmeas, (hm.aux_sym_8886 ℂ O σ _ hs).1]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  simp [hs.2.2.2 y hy]


lemma integral_of_complex_lem_3 (C : AuxNs2555 Y n) (hG : C.aux_sym_8606) (hm : C.MeasurableMeasureIntegralStruct) (hg : C.aux_decl_610) {O : Set (AuxStruct22 n)}
    {σ : AuxStruct22 n → Y} (hs : C.auxDef_2664 O σ) (θ : AuxStruct22 n → ℂ) (j k : Fin n) (w : Y → AuxStruct22 n) :
    ∫ x, aux_sym_352 (w x) (C.lift O σ (complexDef_43 θ j k) x) ∂C.μ =
      ∫ y in O, (w (σ y) k * aux_sym_1609 θ y (aux_decl_1015 j) - w (σ y) j * aux_sym_1609 θ y (aux_decl_1015 k)) := by
  rw [integral_eq_lem_11 C hG hm hg hs]
  simp only [eq_of_complex_lem_662]

lemma integral_eq_zero_lem_10 (C : AuxNs2555 Y n) (hG : C.aux_sym_8606) (hm : C.MeasurableMeasureIntegralStruct) (hg : C.aux_decl_610) {v : Y → AuxStruct22 n}
    (aux_sym_6589 : C.aux_sym_223 v) : ∀ t ∈ aux_sym_4849 C, ∫ x, aux_sym_352 (v x) (t x) ∂C.μ = 0 := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_of_complex_lem_3 C hG hm hg hs]
  have h := aux_sym_6589 O σ hs θ hθ j k
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

lemma of_integral_lem (C : AuxNs2555 Y n) (hG : C.aux_sym_8606) (hm : C.MeasurableMeasureIntegralStruct) (hg : C.aux_decl_610) {α : Y → AuxStruct22 n}
    (hα : ∀ t ∈ aux_sym_4849 C, ∫ x, aux_sym_352 (α x) (t x) ∂C.μ = 0) : C.aux_sym_223 α := by
  intro O σ hs θ hθ j k
  have h := hα _ ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_of_complex_lem_3 C hG hm hg hs] at h
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero]
  rw [h, neg_zero]

lemma subset_of_complex_lem_3 (h_step_6366 : AuxNs1732) {O : Set (AuxStruct22 n)} (hO : IsOpen O) {θ : AuxStruct22 n → ℂ}
    (hθ : auxDef_8083 O θ) (j k : Fin n) :
    ContDiff ℝ ∞ (complexDef_43 θ j k) ∧ HasCompactSupport (complexDef_43 θ j k) ∧
      tsupport (complexDef_43 θ j k) ⊆ O := by
  have hc : ∀ i : Fin n, auxDef_8083 O (fun z => conj (aux_sym_1609 θ z (aux_decl_1015 i))) := fun i =>
    (h_step_6366.parts n O (fun _ => 1) (fun z => aux_sym_1609 θ z (aux_decl_1015 i)) 0 hO contDiffOn_const
      (h_step_6366.parts n O (fun _ => 1) θ (aux_decl_1015 i) hO contDiffOn_const hθ).2.2.2.1).2.1
  refine ⟨((hc j).1.smul contDiff_const).sub ((hc k).1.smul contDiff_const),
    ((hc j).2.1.smul_right (f' := fun _ => aux_decl_1015 k)).sub
      ((hc k).2.1.smul_right (f' := fun _ => aux_decl_1015 j)), ?_⟩
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · exact (tsupport_smul_subset_left _ _).trans (hc j).2.2
  · exact (tsupport_smul_subset_left _ _).trans (hc k).2.2

lemma aux_mem_lem_2673 (C : AuxNs2555 Y n) (h_step_6366 : AuxNs1732) (hm : C.MeasurableMeasureIntegralStruct) (hg : C.aux_decl_610) :
    ∀ t ∈ aux_sym_4849 C, MemLp t 2 C.μ := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := subset_of_complex_lem_3 h_step_6366 hs.1 hθ j k
  have hl := hg.lift (AuxStruct22 n) O σ (complexDef_43 θ j k) hs h1 h2 h3
  exact (hm.cont (AuxStruct22 n) _ (hg.smooth (AuxStruct22 n) _ hl.1).1).2.1 _ 2 hl.2.1

lemma eq_of_complex_nhds_lem_8 {g g' : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : g =ᶠ[𝓝 y] g') : aux_sym_5438 g y = aux_sym_5438 g' y := by
  funext j
  simp only [aux_sym_5438, aux_sym_1609, h.fderiv_eq]

lemma of_complex_lem_613 (h_step_6366 : AuxNs1732) {O : Set (AuxStruct22 n)} (hO : IsOpen O) {θ : AuxStruct22 n → ℂ}
    (hθ : auxDef_8083 O θ) : auxDef_8083 O (fun z => conj (θ z)) :=
  (h_step_6366.parts n O (fun _ => 1) θ 0 hO contDiffOn_const hθ).2.1

lemma of_complex_lem_869 (C : AuxNs2555 Y n) (hm : C.MeasurableMeasureIntegralStruct) (hg : C.aux_decl_610) (aux_sym_4336 : C.AuxNs5246) (h_step_6366 : AuxNs1732)
    {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} (hs : C.auxDef_2664 O σ) {θ : AuxStruct22 n → ℂ} (hθ : auxDef_8083 O θ) :
    MemLp (C.aux_sym_5325 (C.lift O σ (fun z => conj (θ z)))) 2 C.μ ∧
      C.aux_sym_223 (C.aux_sym_5325 (C.lift O σ (fun z => conj (θ z)))) := by
  have hc := of_complex_lem_613 h_step_6366 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hf := aux_sym_4336.aux_sym_5325 _ hl.1
  have hex := aux_sym_4336.exact _ hf.1
  exact ⟨(hm.cont (AuxStruct22 n) _ (hg.smooth (AuxStruct22 n) _ hex.1).1).2.1 _ 2 (hf.2 _ hl.2.1), hex.2⟩

lemma integral_sum_of_complex_lem (C : AuxNs2555 Y n) (hG : C.aux_sym_8606) (hm : C.MeasurableMeasureIntegralStruct) (hg : C.aux_decl_610) (h_step_6366 : AuxNs1732)
    (h_step_35130 : ComplexDerivNormStruct) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} (hs : C.auxDef_2664 O σ)
    {θ : AuxStruct22 n → ℂ} (hθ : auxDef_8083 O θ) (w : Y → AuxStruct22 n) :
    ∫ x, aux_sym_352 (C.aux_sym_5325 (C.lift O σ (fun z => conj (θ z))) x) (w x) ∂C.μ =
      conj (∫ y in O, ∑ j, w (σ y) j * aux_sym_310 θ y (aux_decl_1015 j)) := by
  have := hG.borel
  have hc := of_complex_lem_613 h_step_6366 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hmeas : MeasurableSet (σ '' O) := (hg.aux_sym_8886 O σ hs).1.measurableSet
  have hae : (fun x => aux_sym_352 (C.aux_sym_5325 (C.lift O σ (fun z => conj (θ z))) x) (w x)) =ᵐ[C.μ]
      (σ '' O).indicator (fun x => aux_sym_352 (aux_sym_5438 (fun z => conj (θ z)) (C.p x)) (w x)) := by
    filter_upwards [hm.fld_2129] with x hx
    by_cases h_step_30374 : x ∈ σ '' O
    · rw [Set.indicator_of_mem h_step_30374, AuxNs2555.aux_sym_5325, eq_of_complex_nhds_lem_8 ((hl.2.2 x hx).1 h_step_30374)]
    · rw [Set.indicator_of_notMem h_step_30374, AuxNs2555.aux_sym_5325, eq_of_complex_nhds_lem_8 ((hl.2.2 x hx).2 h_step_30374)]
      simp [aux_sym_5438, aux_sym_1609, aux_sym_352]
  rw [integral_congr_ae hae, integral_indicator hmeas, (hm.aux_sym_8886 ℂ O σ _ hs).1, ← integral_conj]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  have hst : ∀ v, aux_sym_1609 (fun z => conj (θ z)) y v = conj (aux_sym_310 θ y v) :=
    fun v => (h_step_35130.star n θ y v).2
  simp only [hs.2.2.2 y hy, aux_sym_352, aux_sym_5438, hst, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end AuxNs6864

theorem AuxNs6864 : auxDef_797 := by
  intro aux_sym_6199 project n Y _ _ C ψ c a v b hG hψ h_step_20513 ha aux_sym_2075 aux_sym_6589 hvc
  have hg : C.aux_decl_610 := aux_sym_6199.germ n Y C hG
  have hm : C.MeasurableMeasureIntegralStruct := aux_sym_6199.mass n Y C hG
  have aux_sym_4336 : C.AuxNs5246 := aux_sym_6199.form n Y C hG
  obtain ⟨α, h_step_8430, h_step_51275, h_step_26521, h_step_3941⟩ := project n Y C.μ ψ c (AuxNs6864.aux_sym_4849 C)
    a (hm.cont ℝ ψ hψ).1 (hm.fld_2129.mono fun x hx => h_step_20513 x hx)
    (AuxNs6864.aux_mem_lem_2673 C aux_sym_6199.second hm hg) ha
  refine ⟨α, h_step_8430, AuxNs6864.of_integral_lem C hG hm hg h_step_51275, ?_, h_step_26521,
    h_step_3941 v aux_sym_6589 (AuxNs6864.integral_eq_zero_lem_10 C hG hm hg hvc)⟩
  intro O σ hs θ hθ
  obtain ⟨hL, aux_sym_446⟩ := AuxNs6864.of_complex_lem_869 C hm hg aux_sym_4336 aux_sym_6199.second hs hθ
  have key := h_step_3941 _ hL (AuxNs6864.integral_eq_zero_lem_10 C hG hm hg aux_sym_446)
  rw [AuxNs6864.integral_sum_of_complex_lem C hG hm hg aux_sym_6199.second aux_sym_6199.first hs hθ,
    AuxNs6864.integral_sum_of_complex_lem C hG hm hg aux_sym_6199.second aux_sym_6199.first hs hθ] at key
  have aux_sym_4918 := (starRingEnd ℂ).injective key
  rw [aux_sym_2075 O σ hs θ hθ]
  simp only [Function.comp_apply] at aux_sym_4918 ⊢
  rw [aux_sym_4918]

end aux_sym_5167.aux_sym_7962.AuxNs289
