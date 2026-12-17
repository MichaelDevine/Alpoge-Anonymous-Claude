import Proofs.Measure.MeasurableMeasureIntegral32
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701.aux_sym_4884
variable {n r : ℕ}

theorem aux_eq_lem_333 (y : Fin r → E n) (i : Fin r) : aux_decl_365 (aux_sym_229 y) i = y i := by
  funext j; simp only [aux_decl_365, aux_sym_229, Equiv.symm_apply_apply]
theorem aux_eq_lem_12236 (y : E (r * n)) : aux_sym_229 (fun i => aux_decl_365 y i) = y := by
  funext a; simp only [aux_decl_365, aux_sym_229, Prod.mk.eta, Equiv.apply_symm_apply]
theorem eq_of_complex_lem_752 (i i' : Fin r) (j : Fin n) (c : ℂ) :
    aux_decl_365 (Pi.single (finProdFinEquiv (i', j)) c : E (r * n)) i = if i = i' then Pi.single j c else 0 := by
  funext k
  by_cases h : i = i' <;> simp [aux_decl_365, Pi.single_apply, h]

def aux_sym_7426 (f : Fin r → E n → E n) : E (r * n) → E (r * n) := fun z => aux_sym_229 fun i => f i (aux_decl_365 z i)

section
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
def aux_sym_1102 (i : Fin r) : E (r * n) →L[𝕜] E n := ContinuousLinearMap.pi fun j => .proj (finProdFinEquiv (i, j))
def aux_sym_8722 : (Fin r → E n) →L[𝕜] E (r * n) := ContinuousLinearMap.pi fun a =>
  (ContinuousLinearMap.proj (finProdFinEquiv.symm a).2 : E n →L[𝕜] ℂ) ∘L .proj (finProdFinEquiv.symm a).1
variable {𝕜}
def aux_sym_7739 (A : Fin r → E n →L[𝕜] E n) : E (r * n) →L[𝕜] E (r * n) := aux_sym_8722 𝕜 ∘L ContinuousLinearMap.pi fun i => A i ∘L aux_sym_1102 𝕜 i
theorem aux_eq_lem_305 (A : Fin r → E n →L[𝕜] E n) (w : E (r * n)) : aux_sym_7739 A w = aux_sym_229 fun i => A i (aux_decl_365 w i) := rfl
theorem deriv_lem_38 {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, DifferentiableAt 𝕜 (f i) (aux_decl_365 z i)) :
    HasFDerivAt (aux_sym_7426 f) (aux_sym_7739 fun i => fderiv 𝕜 (f i) (aux_decl_365 z i)) z :=
  (aux_sym_8722 𝕜).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => HasFDerivAt.comp z (h i).hasFDerivAt (aux_sym_1102 𝕜 i).hasFDerivAt)
theorem aux_lem_16189 {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt 𝕜 ∞ (f i) (aux_decl_365 z i)) : ContDiffAt 𝕜 ∞ (aux_sym_7426 f) z :=
  (aux_sym_8722 𝕜).contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ContDiffAt.comp z (h i) (aux_sym_1102 𝕜 i).contDiff.contDiffAt)
theorem aux_eq_lem_11577 (A B : Fin r → E n →L[𝕜] E n) : aux_sym_7739 A ∘L aux_sym_7739 B = aux_sym_7739 fun i => A i ∘L B i := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, aux_eq_lem_305, aux_eq_lem_333]
end

theorem aux_eq_lem_9468 (A : Fin r → E n →L[ℝ] E n) : aux_sym_19 (aux_sym_7739 A) = aux_sym_7739 fun i => aux_sym_19 (A i) :=
  ContinuousLinearMap.ext fun _ => funext fun _ => rfl

def aux_sym_2220 : Fin (r * n) ≃ Fin n × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def aux_sym_2926 (g : Fin r → aux_sym_5046 n) : aux_sym_5046 (r * n) := (blockDiagonal g).submatrix aux_sym_2220 aux_sym_2220
theorem aux_eq_lem_14455 (g : Fin r → aux_sym_5046 n) (i i' : Fin r) (j j' : Fin n) :
    aux_sym_2926 g (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = if i = i' then g i j j' else 0 := by
  simp only [aux_sym_2926, aux_sym_2220, submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    blockDiagonal_apply]
theorem aux_eq_lem_16633 (A : Fin r → E n →L[ℝ] E n) : aux_sym_211 (aux_sym_7739 A) = aux_sym_2926 fun i => aux_sym_211 (A i) := by
  ext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [aux_eq_lem_14455]
  show aux_decl_365 (aux_sym_7739 A (Pi.single _ 1)) i j = _
  rw [aux_eq_lem_305, aux_eq_lem_333, eq_of_complex_lem_752]
  by_cases h : i = i' <;> simp [h, aux_sym_211]
theorem aux_eq_lem_785 (A : Fin r → E n →L[ℝ] E n) (g : Fin r → aux_sym_5046 n) : pull (aux_sym_7739 A) (aux_sym_2926 g) = aux_sym_2926 fun i => pull (A i) (g i) := by
  unfold pull
  rw [aux_eq_lem_16633]
  unfold aux_sym_2926
  rw [transpose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal_transpose,
    blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, ← blockDiagonal_mul]
theorem sum_eq_lem_782 (g : Fin r → aux_sym_5046 n) (w v : E (r * n)) : w ⬝ᵥ aux_sym_2926 g *ᵥ v = ∑ i, aux_decl_365 w i ⬝ᵥ g i *ᵥ aux_decl_365 v i := by
  simp only [dotProduct, mulVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [aux_eq_lem_14455, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl
theorem sum_eq_lem_682 (g : Fin r → aux_sym_5046 n) (w : E (r * n)) : auxDef_9734 (aux_sym_2926 g) w = ∑ i, auxDef_9734 (g i) (aux_decl_365 w i) := by
  unfold auxDef_9734
  rw [sum_eq_lem_782, Complex.re_sum]
  rfl
theorem aux_lem_31683 {g : Fin r → aux_sym_5046 n} (h : ∀ i, (g i).PosDef) : (aux_sym_2926 g).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold aux_sym_2926 IsHermitian
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, funext fun i => (h i).1.eq]
  · rw [sum_eq_lem_782]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact Finset.sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg (aux_decl_365 x l))
      ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos (x := aux_decl_365 x i) fun e => ha (congrFun e j)⟩

def aux_sym_8122 : (Fin r → E n) ≃ₜ E (r * n) where
  toFun := aux_sym_229
  invFun y := fun i => aux_decl_365 y i
  left_inv y := funext (aux_eq_lem_333 y)
  right_inv := aux_eq_lem_12236
  continuous_toFun := (aux_sym_8722 ℂ).continuous
  continuous_invFun := continuous_pi fun i => (aux_sym_1102 ℂ i).continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : Y ≃ₜ (Fin r → X))
def aux_sym_5976 (c : Fin r → AuxStruct121 n X) (c' : AuxStruct121 (r * n) Y) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = aux_sym_229 fun i => c i (π y i)
def mk (c : Fin r → AuxStruct121 n X) : AuxStruct121 (r * n) Y :=
  π.transOpenPartialHomeomorph ((OpenPartialHomeomorph.pi c).transHomeomorph aux_sym_8122)
theorem aux_lem_32716 (c : Fin r → AuxStruct121 n X) : aux_sym_5976 π c (mk π c) :=
  ⟨Set.ext fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩, fun _ _ => rfl⟩

variable {π} {c d : Fin r → AuxStruct121 n X} {c' d' : AuxStruct121 (r * n) Y} {y : Y}
theorem aux_sym_5976.aux_sym_208 (h : aux_sym_5976 π c c') : y ∈ c'.source ↔ ∀ i, π y i ∈ (c i).source := by rw [h.1]; rfl
theorem aux_sym_5976.at (h : aux_sym_5976 π c c') (hy : y ∈ c'.source) (i : Fin r) : aux_decl_365 (c' y) i = c i (π y i) := by rw [h.2 y hy, aux_eq_lem_333]
theorem aux_sym_5976.ev (h : aux_sym_5976 π c c') (hy : y ∈ c'.source) {P : Fin r → E n → Prop} (hP : ∀ i, ∀ᶠ z in 𝓝 (c i (π y i)), P i z) :
    ∀ᶠ z in 𝓝 (c' y), ∃ x ∈ c'.source, z = c' x ∧ ∀ i, P i (c i (π x i)) := by
  have e : ∀ i, ∀ᶠ z in 𝓝 (c' y), P i (aux_decl_365 z i) := fun i =>
    ((aux_sym_1102 ℂ i).continuous.tendsto' _ _ (h.at hy i)).eventually (hP i)
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hy), eventually_all.2 e] with z hz hz'
  refine ⟨_, c'.map_target hz, (c'.right_inv hz).symm, fun i => ?_⟩
  rw [← h.at (c'.map_target hz), c'.right_inv hz]
  exact hz' i
theorem aux_sym_5976.aux_sym_7737 (h : aux_sym_5976 π c c') (h' : aux_sym_5976 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source) :
    d' ∘ c'.symm =ᶠ[𝓝 (c' y)] aux_sym_7426 fun i => d i ∘ (c i).symm := by
  filter_upwards [h.ev hy (P := fun _ _ => True) fun _ => Eventually.of_forall fun _ => trivial,
    (c'.continuousAt_symm (c'.map_source hy)).preimage_mem_nhds (d'.open_source.mem_nhds (by rwa [c'.left_inv hy]))] with z hz hz'
  obtain ⟨x, hx, rfl, -⟩ := hz
  show d' (c'.symm (c' x)) = aux_sym_229 fun i => d i ((c i).symm (aux_decl_365 (c' x) i))
  rw [h'.2 _ hz', c'.left_inv hx]
  exact congrArg aux_sym_229 (funext fun i => by rw [h.at hx, (c i).left_inv (h.aux_sym_208.1 hx i)])
theorem aux_sym_5976.aux_sym_79 (h : aux_sym_5976 π c c') (h' : aux_sym_5976 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source)
    (hd : ∀ i, DifferentiableAt ℂ (d i ∘ (c i).symm) (c i (π y i))) :
    DifferentiableAt ℂ (d' ∘ c'.symm) (c' y) ∧ aux_sym_79 c' d' (c' y) = aux_sym_7739 fun i => aux_sym_79 (c i) (d i) (c i (π y i)) := by
  simp only [← h.at hy] at hd ⊢
  exact ⟨((deriv_lem_38 hd).congr_of_eventuallyEq (h.aux_sym_7737 h' hy hy')).differentiableAt,
    ((deriv_lem_38 fun i => (hd i).restrictScalars ℝ).congr_of_eventuallyEq (h.aux_sym_7737 h' hy hy')).fderiv⟩

variable [ChartedSpace (E n) X] [ChartedSpace (E (r * n)) Y]
  (aux_sym_6106 : ∀ y, aux_sym_5976 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (h : aux_sym_5976 π c c') (hc : ∀ i, complexDerivDef_28 (c i))
include aux_sym_6106 h hc
theorem aux_sym_5811 : complexDerivDef_28 c' := fun x₀ x hx =>
  have q := fun i => hc i (π x₀ i) (π x i) ⟨h.aux_sym_208.1 hx.1 i, (aux_sym_6106 x₀).aux_sym_208.1 hx.2 i⟩
  ⟨(h.aux_sym_79 (aux_sym_6106 x₀) hx.1 hx.2 fun i => (q i).1).1, ((aux_sym_6106 x₀).aux_sym_79 h hx.2 hx.1 fun i => (q i).2).1⟩
theorem aux_eq_lem_12503 (hy : y ∈ c'.source) : toP c' (c' y) = aux_sym_7739 (fun i => toP (c i) (c i (π y i))) ∧
    auxDef_3953 c' (c' y) = aux_sym_7739 fun i => auxDef_3953 (c i) (c i (π y i)) := by
  have q := fun i => hc i (π y i) (π y i) ⟨h.aux_sym_208.1 hy i, mem_chart_source _ _⟩
  have e := fun i => (c i).left_inv (h.aux_sym_208.1 hy i)
  simp only [toP, auxDef_3953, c'.left_inv hy, e]
  exact ⟨(h.aux_sym_79 (aux_sym_6106 y) hy (mem_chart_source _ _) fun i => (q i).1).2,
    ((aux_sym_6106 y).aux_sym_79 h (mem_chart_source _ _) hy fun i => (q i).2).2⟩
end aux_sym_7646.aux_sym_8701.aux_sym_4884
