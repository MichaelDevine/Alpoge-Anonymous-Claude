import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs2561

open MeasureTheory Set Filter Topology
open scoped ContDiff
open AuxNs5459 (AuxStruct22 aux_sym_310 aux_sym_1609 aux_decl_1015 aux_sym_3547 auxDef_8083)

variable {n : ℕ}

theorem eq_of_complex_nhds_lem_6 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    aux_sym_1609 f y v = aux_sym_1609 g y v := by
  unfold AuxNs5459.aux_sym_1609; rw [h.fderiv_eq]

theorem eq_of_nhds_lem_11 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    aux_sym_310 f y v = aux_sym_310 g y v := by
  unfold AuxNs5459.aux_sym_310; rw [h.fderiv_eq]

theorem eq_of_complex_nhds_lem_8 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) :
    aux_sym_5438 f y = aux_sym_5438 g y := by
  funext j; exact eq_of_complex_nhds_lem_6 h _

theorem eq_of_nhds_lem {a b : AuxStruct22 n → AuxStruct22 n} {y : AuxStruct22 n} (h : a =ᶠ[𝓝 y] b) :
    complexSumDef_55 a y = complexSumDef_55 b y := by
  unfold complexSumDef_55
  exact Finset.sum_congr rfl fun j _ => eq_of_nhds_lem_11 (h.mono fun z hz => congrFun hz j) _

theorem aux_eq_zero_lem_833 (y : AuxStruct22 n) : aux_sym_5438 (fun _ : AuxStruct22 n => (0 : ℂ)) y = 0 := by
  funext j; simp [aux_sym_5438, AuxNs5459.aux_sym_1609]

theorem aux_eq_zero_lem_294 (y : AuxStruct22 n) : complexSumDef_55 (fun _ : AuxStruct22 n => (0 : AuxStruct22 n)) y = 0 := by
  simp [complexSumDef_55, AuxNs5459.aux_sym_310]

theorem of_complex_lem_967 (hK : ComplexDerivNormStruct) {O : Set (AuxStruct22 n)} (hO : IsOpen O) {g : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (v : AuxStruct22 n) : ContDiffOn ℝ ∞ (fun z => aux_sym_310 g z v) O :=
  fun y hy => ((hK.smooth n g y v (hg.contDiffAt (hO.mem_nhds hy))).1).contDiffWithinAt

theorem integrable_of_complex_lem_4 (hK : AuxNs1732) {O : Set (AuxStruct22 n)} (hO : IsOpen O) {g θ : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (hθ : auxDef_8083 O θ) : IntegrableOn (fun y => g y * θ y) O := by
  have h := (hK.parts n O g θ 0 hO hg hθ).1
  exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {C : AuxNs2555 Y n}

theorem nhds_eq_lem (hG : C.aux_decl_610) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} (hS : C.auxDef_2664 O σ)
    {ξ : AuxStruct22 n} (hξ : ξ ∈ O) :
    σ ξ ∈ C.aux_sym_94 ∧ C.p (σ ξ) = ξ ∧ C.sec (σ ξ) =ᶠ[𝓝 ξ] σ := by
  have hp : C.p (σ ξ) = ξ := hS.2.2.2 ξ hξ
  refine ⟨?_, hp, (hG.aux_sym_8886 O σ hS).2 ξ hξ⟩
  show C.p (σ ξ) ∈ C.base
  rw [hp]; exact hS.2.1 hξ

theorem nhds_lem_5 (hG : C.aux_decl_610) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {K : Set (AuxStruct22 n)} (hf : C.compactDef K f) {x : Y} (hx : x ∈ C.aux_sym_94)
    (hxK : C.p x ∉ K) : f ∘ C.sec x =ᶠ[𝓝 (C.p x)] fun _ => 0 := by
  filter_upwards [hG.eventually_nhds_fld x hx, hf.1.isClosed.isOpen_compl.mem_nhds hxK] with ξ h1 h2
  exact hf.2.2 _ h1.1 (by rw [h1.2.1]; exact h2)

omit [TopologicalSpace Y] in
theorem aux_lem_2110 (hK : ComplexDerivNormStruct) {v : Y → AuxStruct22 n} (aux_sym_6589 : C.AuxNs124 v) : C.auxDef_101 v := by
  intro x hx
  obtain ⟨g, hg⟩ := aux_sym_6589 x hx
  have aux_sym_398 : (v ∘ C.sec x) =ᶠ[𝓝 (C.p x)] aux_sym_5438 g := hg.mono fun ξ h => h.2.symm
  have hgx : ContDiffAt ℝ ∞ g (C.p x) := hg.self_of_nhds.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ aux_sym_398
  rw [contDiffAt_pi]
  intro j
  exact (hK.smooth n g (C.p x) (aux_decl_1015 j) hgx).2

theorem aux_lem_30557 (hK : AuxStruct41) (hG : C.aux_decl_610) {v : Y → AuxStruct22 n} (aux_sym_6589 : C.AuxNs124 v) :
    C.aux_sym_223 v := by
  have hs := aux_lem_2110 hK.first aux_sym_6589
  intro O σ hS θ hθ j k
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (v ∘ σ) O := (hG.smooth (AuxStruct22 n) v hs).2 O σ hS
  have h_step_54076 : ∀ i, ContDiffOn ℝ ∞ (fun y => (v ∘ σ) y i) O := fun i => contDiffOn_pi.mp hc i
  have ht : ∀ w, auxDef_8083 O (fun y => aux_sym_1609 θ y w) := fun w =>
    (hK.second.parts n O _ θ w hO (h_step_54076 j) hθ).2.2.2.1
  have hint : ∀ i w, IntegrableOn (fun y => (v ∘ σ) y i * aux_sym_1609 θ y w) O := fun i w =>
    integrable_of_complex_lem_4 hK.second hO (h_step_54076 i) (ht w)
  have aux_sym_918 : ∫ y in O, (v ∘ σ) y k * aux_sym_1609 θ y (aux_decl_1015 j) =
      -∫ y in O, aux_sym_1609 (fun z => (v ∘ σ) z k) y (aux_decl_1015 j) * θ y :=
    (hK.second.parts n O _ θ (aux_decl_1015 j) hO (h_step_54076 k) hθ).2.2.2.2.2
  have aux_sym_3199 : ∫ y in O, (v ∘ σ) y j * aux_sym_1609 θ y (aux_decl_1015 k) =
      -∫ y in O, aux_sym_1609 (fun z => (v ∘ σ) z j) y (aux_decl_1015 k) * θ y :=
    (hK.second.parts n O _ θ (aux_decl_1015 k) hO (h_step_54076 j) hθ).2.2.2.2.2
  have hsym : EqOn (fun y => aux_sym_1609 (fun z => (v ∘ σ) z k) y (aux_decl_1015 j) * θ y)
      (fun y => aux_sym_1609 (fun z => (v ∘ σ) z j) y (aux_decl_1015 k) * θ y) O := by
    intro ξ hξ
    obtain ⟨hd, hp, h_step_6366⟩ := nhds_eq_lem hG hS hξ
    obtain ⟨g, hg⟩ := aux_sym_6589 _ hd
    rw [hp] at hg
    have e : ∀ i, (fun z => (v ∘ σ) z i) =ᶠ[𝓝 ξ] fun z => aux_sym_1609 g z (aux_decl_1015 i) := fun i =>
      (hg.and h_step_6366).mono fun z h => by
        show v (σ z) i = aux_sym_1609 g z (aux_decl_1015 i)
        rw [← h.2, ← h.1.2]; rfl
    have g2 : ContDiffAt ℝ 2 g ξ := hg.self_of_nhds.1.of_le (by simp)
    simp only
    rw [eq_of_complex_nhds_lem_6 (e k), eq_of_complex_nhds_lem_6 (e j), hK.second.symm n g ξ (aux_decl_1015 k) (aux_decl_1015 j) g2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_sub (hint k _) (hint j _), aux_sym_918, aux_sym_3199, setIntegral_congr_fun hO.measurableSet hsym]
  ring

theorem of_complex_lem_101 (hG : C.aux_decl_610) {u : Y → ℂ} (hu : C.auxDef_101 u) : C.AuxNs124 (C.aux_sym_5325 u) := by
  intro x hx
  refine ⟨u ∘ C.sec x, ?_⟩
  filter_upwards [hG.eventually_nhds_fld x hx] with ξ h
  obtain ⟨hd, hp, hs⟩ := h
  have h1 := hu _ hd
  rw [hp] at h1
  have e : u ∘ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] u ∘ C.sec x := hs.fun_comp u
  refine ⟨h1.congr_of_eventuallyEq e.symm, ?_⟩
  unfold AuxNs2555.aux_sym_5325; rw [hp]; exact (eq_of_complex_nhds_lem_8 e).symm

theorem of_complex_lem_56 (hG : C.aux_decl_610) {u : Y → ℂ} {K : Set (AuxStruct22 n)} (hu : C.compactDef K u) :
    C.compactDef K (C.aux_sym_5325 u) := by
  refine ⟨hu.1, hu.2.1, fun x hx hxK => ?_⟩
  unfold AuxNs2555.aux_sym_5325
  rw [eq_of_complex_nhds_lem_8 (nhds_lem_5 hG hu hx hxK), aux_eq_zero_lem_833]

theorem aux_lem_23410 (hK : ComplexDerivNormStruct) (hG : C.aux_decl_610) {a : Y → AuxStruct22 n} (ha : C.auxDef_101 a) :
    C.auxDef_101 (C.aux_sym_3308 a) := by
  intro x hx
  have e : C.aux_sym_3308 a ∘ C.sec x =ᶠ[𝓝 (C.p x)] complexSumDef_55 (a ∘ C.sec x) := by
    filter_upwards [hG.eventually_nhds_fld x hx] with ξ h
    show C.aux_sym_3308 a (C.sec x ξ) = _
    unfold AuxNs2555.aux_sym_3308; rw [h.2.1]; exact eq_of_nhds_lem (h.2.2.fun_comp a)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  unfold complexSumDef_55
  refine ContDiffAt.sum fun j _ => ?_
  exact (hK.smooth n _ _ _ (contDiffAt_pi.mp (ha x hx) j)).1

theorem aux_lem_12620 (hK : AuxStruct41) (hG : C.aux_decl_610) {a : Y → AuxStruct22 n} (ha : C.auxDef_101 a) :
    C.complexDef_408 a (C.aux_sym_3308 a) := by
  intro O σ hS θ hθ
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (a ∘ σ) O := (hG.smooth (AuxStruct22 n) a ha).2 O σ hS
  have h_step_54076 : ∀ j, ContDiffOn ℝ ∞ (fun y => (a ∘ σ) y j) O := fun j => contDiffOn_pi.mp hc j
  have P : ∀ j, ∫ y in O, (a ∘ σ) y j * aux_sym_310 θ y (aux_decl_1015 j) =
      -∫ y in O, aux_sym_310 (fun z => (a ∘ σ) z j) y (aux_decl_1015 j) * θ y := fun j =>
    (hK.second.parts n O _ θ (aux_decl_1015 j) hO (h_step_54076 j) hθ).2.2.2.2.1
  have aux_sym_8671 : ∀ j, IntegrableOn (fun y => (a ∘ σ) y j * aux_sym_310 θ y (aux_decl_1015 j)) O := fun j =>
    integrable_of_complex_lem_4 hK.second hO (h_step_54076 j) (hK.second.parts n O _ θ (aux_decl_1015 j) hO (h_step_54076 j) hθ).2.2.1
  have aux_sym_10340 : ∀ j, IntegrableOn (fun y => aux_sym_310 (fun z => (a ∘ σ) z j) y (aux_decl_1015 j) * θ y) O :=
    fun j => integrable_of_complex_lem_4 hK.second hO (of_complex_lem_967 hK.first hO (h_step_54076 j) _) hθ
  have e : EqOn (fun y => (C.aux_sym_3308 a ∘ σ) y * θ y)
      (fun y => ∑ j, aux_sym_310 (fun z => (a ∘ σ) z j) y (aux_decl_1015 j) * θ y) O := by
    intro ξ hξ
    obtain ⟨_, hp, h_step_6366⟩ := nhds_eq_lem hG hS hξ
    show C.aux_sym_3308 a (σ ξ) * θ ξ = _
    unfold AuxNs2555.aux_sym_3308
    rw [hp, eq_of_nhds_lem (h_step_6366.fun_comp a), complexSumDef_55, Finset.sum_mul]
  rw [setIntegral_congr_fun hO.measurableSet e, integral_finsetSum _ (fun j _ => aux_sym_10340 j),
    integral_finsetSum _ (fun j _ => aux_sym_8671 j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P j, neg_neg]

theorem aux_lem_28804 (hG : C.aux_decl_610) {a : Y → AuxStruct22 n} {K : Set (AuxStruct22 n)} (ha : C.compactDef K a) :
    C.compactDef K (C.aux_sym_3308 a) := by
  refine ⟨ha.1, ha.2.1, fun x hx hxK => ?_⟩
  unfold AuxNs2555.aux_sym_3308
  rw [eq_of_nhds_lem (nhds_lem_5 hG ha hx hxK), aux_eq_zero_lem_294]

omit [TopologicalSpace Y] in
theorem eq_of_complex_lem_48 (hK : ComplexDerivNormStruct) {a a' : Y → AuxStruct22 n} (c : ℂ) (ha : C.auxDef_101 a)
    (ha' : C.auxDef_101 a') : C.auxDef_101 (a + a') ∧ C.auxDef_101 (c • a) ∧ ∀ x ∈ C.aux_sym_94,
      C.aux_sym_3308 (a + a') x = C.aux_sym_3308 a x + C.aux_sym_3308 a' x ∧ C.aux_sym_3308 (c • a) x = c * C.aux_sym_3308 a x := by
  have d : ∀ (b : Y → AuxStruct22 n), C.auxDef_101 b → ∀ x ∈ C.aux_sym_94, ∀ j,
      DifferentiableAt ℝ (fun z => (b ∘ C.sec x) z j) (C.p x) := fun b hb x hx j =>
    (contDiffAt_pi.mp (hb x hx) j).differentiableAt (by simp)
  refine ⟨fun x hx => (ha x hx).add (ha' x hx), fun x hx => (ha x hx).const_smul c,
    fun x hx => ⟨?_, ?_⟩⟩
  · unfold AuxNs2555.aux_sym_3308 complexSumDef_55
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hK.ring n _ _ (C.p x) (aux_decl_1015 j) (d a ha x hx j) (d a' ha' x hx j)).1
  · unfold AuxNs2555.aux_sym_3308 complexSumDef_55
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (hK.ring n (fun _ => c) _ (C.p x) (aux_decl_1015 j) (differentiableAt_const c)
      (d a ha x hx j)).2.2.2.2.1
    have h0 : aux_sym_310 (fun _ : AuxStruct22 n => c) (C.p x) (aux_decl_1015 j) = 0 := by simp [AuxNs5459.aux_sym_310]
    rw [h0, zero_mul, add_zero] at h
    exact h

theorem aux_eq_lem_16111 (hK : AuxNs1732) (hG : C.aux_decl_610) (hb : IsOpen C.base) {φ : Y → ℝ}
    {κ : AuxStruct22 n → ℝ} (hφ : C.auxDef_101 φ) (hκ : ContDiffOn ℝ ∞ κ C.base) :
    C.auxDef_101 (fun x => φ x + κ (C.p x)) ∧ ∀ x ∈ C.aux_sym_94, ∀ v,
      C.aux_sym_5807 (fun x => φ x + κ (C.p x)) x v = C.aux_sym_5807 φ x v + aux_sym_3547 κ (C.p x) v := by
  have e : ∀ x ∈ C.aux_sym_94, (fun x => φ x + κ (C.p x)) ∘ C.sec x =ᶠ[𝓝 (C.p x)]
      fun z => (φ ∘ C.sec x) z + κ z := by
    intro x hx
    filter_upwards [hG.pull ℝ κ x hx] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  have hk : ∀ x ∈ C.aux_sym_94, ContDiffAt ℝ ∞ κ (C.p x) := fun x hx =>
    hκ.contDiffAt (hb.mem_nhds hx)
  refine ⟨fun x hx => ((hφ x hx).add (hk x hx)).congr_of_eventuallyEq (e x hx),
    fun x hx v => ?_⟩
  unfold AuxNs2555.aux_sym_5807
  rw [(hK.fld_149 n _ _ _ v).2 (e x hx)]
  exact (hK.fld_240 n _ _ 0 _ v ((hφ x hx).of_le (by simp))
    ((hk x hx).of_le (by simp))).1

theorem aux_sym_4531 (hK : AuxStruct41) (hG : C.aux_decl_610) (hb : IsOpen C.base) : C.AuxNs5246 where
  exact _ aux_sym_6589 := ⟨aux_lem_2110 hK.first aux_sym_6589, aux_lem_30557 hK hG aux_sym_6589⟩
  aux_sym_5325 _ hu := ⟨of_complex_lem_101 hG hu, fun _ h => of_complex_lem_56 hG h⟩
  aux_sym_3308 _ ha := ⟨aux_lem_23410 hK.first hG ha, aux_lem_12620 hK hG ha, fun _ h => aux_lem_28804 hG h⟩
  linear _ _ c ha ha' := eq_of_complex_lem_48 hK.first c ha ha'
  aux_sym_5807 _ _ hφ hκ := aux_eq_lem_16111 hK.second hG hb hφ hκ

end AuxNs2561

theorem AuxNs2561 : auxDef_11177 := by
  intro hK h_step_52494 n Y _ _ C hC
  exact AuxNs2561.aux_sym_4531 hK (h_step_52494 n Y C hC) hC.isOpen

end aux_sym_5167.aux_sym_7962.AuxNs289
