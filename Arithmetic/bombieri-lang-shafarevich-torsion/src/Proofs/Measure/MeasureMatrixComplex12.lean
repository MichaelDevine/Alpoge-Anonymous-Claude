import Proofs.Measure.MeasurableMeasureIntegral20

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701.aux_sym_5465
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n}
  {A A' : Set (E n)} {χ : E n → ℝ} {α β : E n → V →L[ℂ] V} {f f' : E n → V} {c : AuxStruct121 n Z.M} {F F₁ F₂ : (E n → V) → E n → V}

abbrev aux_sym_341 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => χ y • 1
def aux_sym_3558 (G : AuxNs3443 n V) (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => G.e (fderiv ℝ (fun z => (χ z : ℂ)) y)
def aux_sym_9993 (F : (E n → V) → E n → V) : Prop := ∀ A f, AuxNs147 A f → (∃ A', AuxNs147 A' (F f)) ∧
  ∀ A' f' (a : ℂ), AuxNs147 A' f' → F (a • f + f') = a • F f + F f'

theorem aux_lem_3363 {M : ℝ} (h : complexDef_456 F M) : aux_sym_9993 F := fun A f hf => ⟨(h A f hf).1, (h A f hf).2.2⟩
theorem aux_lem_30729 (h : AuxNs147 A χ) : AuxNs147 A (aux_sym_341 V χ) :=
  ⟨h.1, h.2.1.smul contDiff_const, fun y hy => by simp only [aux_sym_341, h.2.2 y hy, zero_smul]⟩
theorem aux_sym_822 (h : AuxNs147 A χ) : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp h.2.1
theorem aux_lem_20772 (h : AuxNs147 A χ) : AuxNs147 A (aux_sym_3558 G χ) := by
  refine ⟨h.1, (G.e.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.1 (aux_sym_822 h)).2, fun y hy => ?_⟩
  have : (fun z => (χ z : ℂ)) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (h.1.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by simp [h.2.2 z hz]
  simp only [aux_sym_3558, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
theorem aux_lem_7257 (h : ContDiff ℝ ∞ α) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => α y (f y) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h).clm_apply hf
theorem aux_lem_1845 (h : AuxNs147 A α) (hf : ContDiff ℝ ∞ f) : AuxNs147 A fun y => α y (f y) :=
  ⟨h.1, aux_lem_7257 h.2.1 hf, fun y hy => by simp only [h.2.2 y hy, ContinuousLinearMap.zero_apply]⟩
theorem aux_lem_31133 (h : ContDiff ℝ ∞ α) (h' : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun y => α y * β y :=
  (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).contDiff.comp h).clm_apply h'
theorem aux_lem_24197 (h : AuxNs147 A α) (h' : ContDiff ℝ ∞ β) : (AuxNs147 A fun y => α y * β y) ∧ AuxNs147 A fun y => β y * α y :=
  ⟨⟨h.1, aux_lem_31133 h.2.1 h', fun y hy => by simp only [h.2.2 y hy, zero_mul]⟩,
    h.1, aux_lem_31133 h' h.2.1, fun y hy => by simp only [h.2.2 y hy, mul_zero]⟩
theorem aux_lem_28076 (h : AuxNs147 A f) (h' : AuxNs147 A' f') : AuxNs147 (A ∪ A') fun y => f y - f' y :=
  ⟨h.1.union h'.1, h.2.1.sub h'.2.1, fun y hy => by
    simp only [h.2.2 y fun q => hy (Or.inl q), h'.2.2 y fun q => hy (Or.inr q), sub_zero]⟩
theorem aux_eq_lem_11028 (h : AuxNs147 A f) (h' : AuxNs147 A' f') (a : ℂ) : G.aux_sym_6275 (a • f + f') = a • G.aux_sym_6275 f + G.aux_sym_6275 f' := by
  funext y
  have e : fderiv ℝ (a • f + f') y = a • fderiv ℝ f y + fderiv ℝ f' y :=
    (((h.2.1.differentiable (by simp) y).hasFDerivAt.const_smul a).add (h'.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
  have hz : ∀ j, aux_sym_874 j (a • f + f') y = a • aux_sym_874 j f y + aux_sym_874 j f' y := fun j => by
    simp only [aux_sym_874, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  have hb : ∀ j, aux_decl_11 j (a • f + f') y = a • aux_decl_11 j f y + aux_decl_11 j f' y := fun j => by
    simp only [aux_decl_11, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, hz, hb, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Pi.add_apply, Pi.smul_apply, smul_add]
  abel
theorem aux_eq_lem_2460 (f f' : E n → V) : G.ext c (fun y => f y + f' y) = G.ext c f + G.ext c f' := by
  funext x
  by_cases h : x ∈ c.source
  · simp only [AuxNs3443.ext, Pi.add_apply, Set.indicator_of_mem h, map_add]
  · simp only [AuxNs3443.ext, Pi.add_apply, Set.indicator_of_notMem h, add_zero]
theorem aux_eq_lem_15189 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ (fun z => β z (G.rep u c z)) + F₂ fun z => β z (G.rep u c z)) :
    aux_decl_588 G c α F β u = aux_decl_588 G c α F₁ β u + aux_decl_588 G c α F₂ β u := by
  unfold aux_decl_588
  rw [h, ← aux_eq_lem_2460]
  simp only [Pi.add_apply, map_add]
theorem aux_eq_lem_11954 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ fun z => β z (G.rep u c z)) :
    aux_decl_588 G c α F β u = aux_decl_588 G c α F₁ β u := by
  unfold aux_decl_588
  rw [h]
theorem aux_decl_401 (k : ℕ) : (1 / ((k : ℝ) + 1)) > 0 := by positivity
theorem aux_le_lem_9643 {a C : ℝ} (h : a ≤ C * aux_sym_1247 f) : a ≤ |C| * aux_sym_1247 f := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

variable [FiniteDimensional ℂ V] (H : AuxStruct12) (K : AuxNs400 G Z)
include H

theorem aux_lem_21923 (h : AuxNs147 A f) : AuxNs147 A (G.aux_sym_6275 f) := by
  obtain ⟨κ, hκ⟩ := H.aux_sym_3065.1 n
  obtain ⟨C, h5⟩ := H.aux_sym_3065.2 n V G κ hκ
  exact (h5 1 one_pos A f h).2.2.2.2.1
theorem aux_lem_28733 {C : ℝ} (hF : aux_sym_9993 F) (h : ∀ A f, AuxNs147 A f → aux_sym_1247 (G.aux_sym_6275 (F f)) ≤ C * aux_sym_1247 f) : complexDef_456 (fun f => G.aux_sym_6275 (F f)) |C| := by
  intro A f hf
  obtain ⟨⟨B, hB⟩, e⟩ := hF A f hf
  refine ⟨⟨B, aux_lem_21923 H hB⟩, aux_le_lem_9643 (h A f hf), fun A' f' a hf' => ?_⟩
  obtain ⟨⟨B', hB'⟩, -⟩ := hF A' f' hf'
  change G.aux_sym_6275 (F (a • f + f')) = a • G.aux_sym_6275 (F f) + G.aux_sym_6275 (F f')
  rw [e A' f' a hf', aux_eq_lem_11028 hB hB']
theorem aux_lem_3325 (G : AuxNs3443 n V) {κ : E n → ℝ} (hκ : AuxNs1583 κ) {ε : ℝ} (hε : ε > 0) : complexDef_456 (integralNormDef_2 κ ε : (E n → V) → E n → V) 1 := by
  obtain ⟨C, h5⟩ := H.aux_sym_3065.2 n V G κ hκ
  intro A f hf
  have := h5 ε hε A f hf
  exact ⟨⟨_, this.1⟩, by rw [one_mul]; exact this.2.2.1, fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').1⟩
theorem aux_eq_lem_6477 (h : AuxNs147 A χ) {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    G.aux_sym_6275 (fun z => aux_sym_341 V χ z (f z)) y = aux_sym_341 V χ y (G.aux_sym_6275 f y) + aux_sym_3558 G χ y (f y) :=
  ((H.aux_sym_10280 n V G f y hf).2.2.2.2.2.2.2.2.2.1 _ (aux_sym_822 h).contDiffAt).1
theorem aux_eq_lem_15865 (aux_sym_10448 : detDef_3 c) (s : K.S) {y : E n} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.aux_sym_6275 (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact ((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c aux_sym_10448 y hy
theorem aux_lem_16171 (aux_sym_10448 : detDef_3 c) (sub : A ⊆ c.target) (h : AuxNs147 A β) (s : K.S) : AuxNs147 A fun z => β z (G.rep (K.ι s) c z) :=
  (H.aux_sym_8961.2 n V A c.target (G.rep (K.ι s) c) h.1 c.open_target sub fun _ hy => (aux_eq_lem_15865 H K aux_sym_10448 s hy).1.contDiffWithinAt).2
    (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) β h
theorem aux_eq_lem_2387 (aux_sym_10448 : detDef_3 c) (sub : A ⊆ c.target) (h : AuxNs147 A χ) (hβ : AuxNs147 A β) (hF : aux_sym_9993 F) {s w : K.S}
    (e : K.ι w = aux_decl_588 G c (aux_sym_341 V χ) F β (K.ι s)) :
    K.ι (K.d w) = aux_decl_588 G c (aux_sym_341 V χ) (fun f => G.aux_sym_6275 (F f)) β (K.ι s) + aux_decl_588 G c (aux_sym_3558 G χ) F β (K.ι s) := by
  obtain ⟨⟨B, hB⟩, -⟩ := hF _ _ (aux_lem_16171 H K aux_sym_10448 sub hβ s)
  rw [K.d_eq, e]
  unfold aux_decl_588
  rw [((H.D2 n V G Z).2.2.2 c A _ aux_sym_10448 sub (aux_lem_1845 (aux_lem_30729 h) hB.2.1)).2.2, ← aux_eq_lem_2460]
  exact congrArg _ (funext fun y => aux_eq_lem_6477 H h hB.2.1.contDiffAt)
theorem aux_eq_lem_15145 (aux_sym_10448 : detDef_3 c) (sub : A ⊆ c.target) (h : AuxNs147 A χ) (hF : aux_sym_9993 F) (s : K.S) :
    aux_decl_588 G c α (fun f => F (G.aux_sym_6275 f)) (aux_sym_341 V χ) (K.ι s) = aux_decl_588 G c α F (aux_sym_341 V χ) (K.ι (K.d s)) + aux_decl_588 G c α F (aux_sym_3558 G χ) (K.ι s) := by
  have t0 := aux_lem_16171 H K aux_sym_10448 sub (aux_lem_30729 h) s
  have t1 := aux_lem_16171 H K aux_sym_10448 sub (aux_lem_30729 h) (K.d s)
  have t2 := aux_lem_16171 H K aux_sym_10448 sub (aux_lem_20772 (G := G) h) s
  have e : (G.aux_sym_6275 fun z => aux_sym_341 V χ z (G.rep (K.ι s) c z)) =
      (1 : ℂ) • (fun z => aux_sym_341 V χ z (G.rep (K.ι (K.d s)) c z)) + fun z => aux_sym_3558 G χ z (G.rep (K.ι s) c z) := by
    rw [one_smul]
    funext y
    by_cases hy : y ∈ A
    · have r := aux_eq_lem_15865 H K aux_sym_10448 s (sub hy)
      rw [aux_eq_lem_6477 H h r.1, ← r.2]
      rfl
    · rw [(aux_lem_21923 H t0).2.2 y hy]
      exact ((congrArg₂ (· + ·) (t1.2.2 y hy) (t2.2.2 y hy)).trans (add_zero 0)).symm
  unfold aux_decl_588
  rw [← aux_eq_lem_2460]
  refine congrArg _ (funext fun y => ?_)
  change α y (F (G.aux_sym_6275 fun z => aux_sym_341 V χ z (G.rep (K.ι s) c z)) y) = _
  rw [e, (hF _ _ t1).2 _ _ 1 t2, one_smul, Pi.add_apply, map_add]
omit H [FiniteDimensional ℂ V] in
theorem aux_sym_6057 {m : ℕ} {c : Fin m → AuxStruct121 n Z.M} {χ : Fin m → E n → ℝ} {κ : E n → ℝ} {J : ℕ → K.S →L[ℂ] K.S} (aux_sym_5952 : complexSumDef_47 K c χ κ J) {k : ℕ}
    {X : Fin m → K.S →L[ℂ] K.S} (e : ∀ l s, K.ι (X l s) = aux_decl_588 G (c l) (aux_sym_341 V (χ l)) (integralNormDef_2 κ (1 / ((k : ℝ) + 1))) (aux_sym_341 V (χ l)) (K.ι s))
    (s : K.S) : J k s = ∑ l, X l s := K.inj (by
  rw [aux_sym_5952, map_sum]
  exact Finset.sum_congr rfl fun l _ => (e l s).symm)

end aux_sym_7646.aux_sym_8701.aux_sym_5465
