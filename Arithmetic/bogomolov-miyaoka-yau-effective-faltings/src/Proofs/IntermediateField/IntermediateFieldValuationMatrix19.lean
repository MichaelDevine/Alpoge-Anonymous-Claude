import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

namespace AuxNs393

def aux_sym_3349 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) : (Fin ρ → Ω) ≃ₗ[Ω] (Fin ρ → Ω) :=
  { Matrix.vecMulLinear m with
    invFun := (· ᵥ* m⁻¹)
    left_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)]
    right_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)] }

theorem eq_of_matrix_det_lem_31 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    aux_sym_3349 m hm v = v ᵥ* m := rfl

theorem eq_of_matrix_det_lem_65 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    (aux_sym_3349 m hm).symm v = v ᵥ* m⁻¹ := rfl

theorem eq_of_matrix_finset_lem_3 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (AuxNs5020 Ω F ρ)) :
    aux_sym_6786 (d.image (AuxNs5020.aux_sym_78 m)) = aux_sym_6786 d := by
  funext V; simp [aux_sym_6786, Finset.sup_image, Function.comp_def, AuxNs5020.aux_sym_78]

theorem eq_of_matrix_finset_lem_8 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (AuxNs5020 Ω F ρ)) :
    aux_sym_178 (d.image (AuxNs5020.aux_sym_78 m)) = aux_sym_178 d := by
  funext V; simp [aux_sym_178, Finset.sup_image, Function.comp_def, AuxNs5020.aux_sym_78]

theorem eq_of_matrix_finset_lem_5 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (AuxNs5020 Ω F ρ)) :
    aux_sym_4847 (d.image (AuxNs5020.aux_sym_78 m)) = (aux_sym_4847 d).image (· ᵥ* m) := by
  simp [aux_sym_4847, Finset.image_image, Function.comp_def, AuxNs5020.aux_sym_78]

theorem alg_hom_eq_of_matrix_finset_lem (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (AuxNs5020 Ω F ρ)) :
    aux_sym_7356 (d.image (AuxNs5020.aux_sym_78 m)) = (aux_sym_7356 d).image fun g => (g.1 ᵥ* m.map (algebraMap Ω F), g.2) := by
  simp [aux_sym_7356, Finset.image_image, Function.comp_def, AuxNs5020.aux_sym_78]

theorem eq_of_valuation_matrix_lem (b : Valuation Ω ℝ≥0) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (d : Finset (AuxNs5020 Ω F ρ)) : aux_decl_65 b (d.image (AuxNs5020.aux_sym_78 m)) = (· ᵥ* m) '' aux_decl_65 b d := by
  have hs : Submodule.span b.integer (aux_sym_4847 (d.image (AuxNs5020.aux_sym_78 m)) : Set (Fin ρ → Ω)) =
      (Submodule.span b.integer (aux_sym_4847 d : Set (Fin ρ → Ω))).map
        (((aux_sym_3349 m hm).restrictScalars b.integer : (Fin ρ → Ω) ≃ₗ[b.integer] (Fin ρ → Ω)) :
          (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω)) := by
    rw [← Submodule.span_image, eq_of_matrix_finset_lem_5, Finset.coe_image]; rfl
  ext v
  simp only [aux_decl_65, Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_image, hs, Submodule.mem_map_equiv]
  constructor
  · intro h
    refine ⟨v ᵥ* m⁻¹, fun i hi => ?_, ?_⟩
    · simpa [AuxNs5020.aux_sym_78, LinearEquiv.restrictScalars_symm_apply, eq_of_matrix_det_lem_65, Matrix.smul_vecMul]
        using h hi
    · simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)]
  · rintro ⟨w, hw, rfl⟩ i hi
    simpa [AuxNs5020.aux_sym_78, eq_of_matrix_det_lem_65, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)] using hw i hi

theorem eq_of_matrix_lem_761 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (V : ValuationSubring F) :
    (E.aux_sym_78 m).aux_sym_260 V ᵥ* m.map (algebraMap Ω F) = E.aux_sym_260 V := by
  by_cases hx : E.X.x ∈ V
  · have h1 : (E.aux_sym_78 m).aux_sym_260 V = 0 := funext fun j => by simp [Ext.aux_sym_260, Ext.aux_sym_78, hx]
    have h2 : E.aux_sym_260 V = 0 := funext fun j => by simp [Ext.aux_sym_260, hx]
    rw [h1, h2, Matrix.zero_vecMul]
  · have h1 : (E.aux_sym_78 m).aux_sym_260 V = E.h ᵥ* m⁻¹.map (algebraMap Ω F) := funext fun j => by simp [Ext.aux_sym_260, Ext.aux_sym_78, hx]
    have h2 : E.aux_sym_260 V = E.h := funext fun j => by simp [Ext.aux_sym_260, hx]
    rw [h1, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

theorem of_matrix_det_lem_49 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (n : ℕ)
    (d : Finset (AuxNs5020 Ω F ρ)) (h : aux_sym_7570 (E.aux_sym_78 m) n d) : aux_sym_7570 E n (d.image (AuxNs5020.aux_sym_78 m)) := by
  obtain ⟨⟨⟨i, hi, hc⟩, h_step_26873⟩, h_step_6366⟩ := h
  refine ⟨⟨⟨AuxNs5020.aux_sym_78 m i, Finset.mem_image_of_mem _ hi, hc⟩, ?_⟩, fun V hV => ?_⟩
  · have e : ((· ᵥ* m) '' (aux_sym_4847 d : Set (Fin ρ → Ω))) =
        ((aux_sym_3349 m hm : (Fin ρ → Ω) →ₗ[Ω] (Fin ρ → Ω)) '' (aux_sym_4847 d : Set (Fin ρ → Ω))) := rfl
    rw [eq_of_matrix_finset_lem_5, Finset.coe_image, e, Submodule.span_image, h_step_26873, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h1, h2, h3⟩ := h_step_6366 V hV
  refine ⟨by rw [eq_of_matrix_finset_lem_3]; exact h1, by rw [eq_of_matrix_finset_lem_8]; exact h2, ?_⟩
  rw [Finset.forall_mem_image]
  intro i hi j
  rw [eq_of_matrix_finset_lem_3]
  have hw : ∀ k, V.valuation (i.g.1 k - i.g.2 * (E.aux_sym_78 m).aux_sym_260 V k) ≤ aux_sym_6786 d V := h3 i hi
  have key : (AuxNs5020.aux_sym_78 m i).g.1 j - (AuxNs5020.aux_sym_78 m i).g.2 * E.aux_sym_260 V j =
      ∑ k, (i.g.1 k - i.g.2 * (E.aux_sym_78 m).aux_sym_260 V k) * algebraMap Ω F (m k j) := by
    rw [← eq_of_matrix_lem_761 E m hm V]
    simp only [AuxNs5020.aux_sym_78, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ aux_sym_6786 d V * 1 := mul_le_mul' (hw k) ((V.valuation_le_one_iff _).2 (hV _))
    _ = aux_sym_6786 d V := mul_one _

theorem alg_hom_eq_of_matrix_lem_19 (κ : Fin ρ → Ω) (m : Matrix (Fin ρ) (Fin ρ) Ω) (g : aux_sym_5458 F ρ) :
    aux_sym_7793 κ (g.1 ᵥ* m.map (algebraMap Ω F), g.2) = aux_sym_7793 (m *ᵥ κ) g := by
  simp only [aux_sym_7793, Prod.mk.injEq, and_true]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

theorem alg_hom_of_matrix_lem_8 (m : Matrix (Fin ρ) (Fin ρ) Ω) (E P : Set (Fin ρ → Ω)) (G : Set (aux_sym_5458 F ρ))
    (V : ValuationSubring F) (u x σ : F) (h : AuxNs38 E P G V u x σ) :
    AuxNs38 ((· ᵥ* m) '' E) ((· ᵥ* m) '' P)
      ((fun g : aux_sym_5458 F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G) V u x σ := by
  obtain ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hw⟩ := h
  let T₀ : aux_sym_5458 F ρ →ₗ[F] aux_sym_5458 F ρ := (Matrix.vecMulLinear (m.map (algebraMap Ω F))).prodMap LinearMap.id
  let T : aux_sym_5458 F ρ →ₗ[V] aux_sym_5458 F ρ := T₀.restrictScalars V
  have hT : ∀ (w : Fin ρ → F) (σ : F), T (w, σ) = (w ᵥ* m.map (algebraMap Ω F), σ) := fun _ _ => rfl
  have h_step_73 : ∀ (u : F) (g : aux_sym_5458 F ρ), T (u • g) = u • T g := fun u g => T₀.map_smul u g
  have aux_sym_10764 : ∀ e : Fin ρ → Ω, T (up F e) = up F (e ᵥ* m) := by
    intro e
    rw [up, hT]
    simp only [up, Prod.mk.injEq, and_true]
    funext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine ⟨(c • p₀) ᵥ* m, Set.mem_image_of_mem _ hp,
    ⟨c, p₀ ᵥ* m, Set.mem_image_of_mem _ hp₀, Matrix.smul_vecMul _ _ _⟩, w ᵥ* m.map (algebraMap Ω F), ?_⟩
  have e1 : (fun g : aux_sym_5458 F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G = T '' G := rfl
  have e2 : T '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c • p₀), (w, σ)}) =
      (fun e => u • up F e) '' ((· ᵥ* m) '' E) ∪
        {(u / x) • up F ((c • p₀) ᵥ* m), (w ᵥ* m.map (algebraMap Ω F), σ)} := by
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton, Set.image_image, Set.image_image, h_step_73, aux_sym_10764, hT]
    congr 1
    exact Set.image_congr fun e _ => by rw [h_step_73, aux_sym_10764]
  rw [e1, Submodule.span_image, hw, ← Submodule.span_image, e2]

theorem of_finset_lem_176 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (AuxNs5020 Ω F ρ)) (V : ValuationSubring F) (h : AuxNs3805 t (E.aux_sym_78 m) b d V) :
    AuxNs3805 t E b (d.image (AuxNs5020.aux_sym_78 m)) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, aux_sym_10045, hxV, hS, heq⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [eq_of_matrix_finset_lem_3]; exact aux_sym_10045, hxV, ?_, heq⟩
  rw [eq_of_valuation_matrix_lem b m hm, eq_of_matrix_finset_lem_5, alg_hom_eq_of_matrix_finset_lem]
  simp only [Finset.coe_image]
  exact alg_hom_of_matrix_lem_8 m _ _ _ V u x σ hS

theorem of_matrix_finset_lem_2 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (AuxNs5020 Ω F ρ))
    (V : ValuationSubring F) (h : submoduleDef_63 (E.aux_sym_78 m) d V) : submoduleDef_63 E (d.image (AuxNs5020.aux_sym_78 m)) V := by
  rw [submoduleDef_63, Finset.forall_mem_image]
  intro i hi
  have e : aux_sym_7793 E.κ (AuxNs5020.aux_sym_78 m i).g = aux_sym_7793 (E.aux_sym_78 m).κ i.g := alg_hom_eq_of_matrix_lem_19 E.κ m i.g
  rw [e]
  refine Submodule.span_mono ?_ (h i hi)
  rintro ω ⟨i', hi', i'', hi'', rfl⟩
  exact ⟨AuxNs5020.aux_sym_78 m i', Finset.mem_image_of_mem _ hi', AuxNs5020.aux_sym_78 m i'', Finset.mem_image_of_mem _ hi'', rfl⟩

theorem alg_hom_le_of_valuation_matrix_lem (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (AuxNs5020 Ω F ρ))
    (h : ∃ c : L, ∀ v ∈ aux_decl_65 b d, b ((E.aux_sym_78 m).κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) :
    ∃ c : L, ∀ v ∈ aux_decl_65 b (d.image (AuxNs5020.aux_sym_78 m)), b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [eq_of_valuation_matrix_lem b m hm]
  rintro _ ⟨v, aux_sym_6589, rfl⟩
  have e : E.κ ⬝ᵥ (v ᵥ* m) = (E.aux_sym_78 m).κ ⬝ᵥ v := by
    show E.κ ⬝ᵥ (v ᵥ* m) = (m *ᵥ E.κ) ⬝ᵥ v
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  rw [e]
  exact hc v aux_sym_6589

theorem det_ne_zero_of_submodule_lem (O : Subring Ω) (mm m' : Matrix (Fin ρ) (Fin ρ) Ω)
    (h : ∀ j, m' j ∈ Submodule.span O (Set.range mm)) (h' : m'.det ≠ 0) : mm.det ≠ 0 := by
  have hc : ∀ j, ∃ c : Fin ρ → Ω, ∑ k, c k • mm k = m' j := by
    intro j
    have hj : m' j ∈ Submodule.span Ω (Set.range mm) :=
      (Submodule.span_le (p := (Submodule.span Ω (Set.range mm)).restrictScalars O)).2
        Submodule.subset_span (h j)
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hj
  choose C hC using hc
  have e : m' = Matrix.of C * mm := by
    ext j k
    rw [← hC j]
    simp [Matrix.mul_apply, Finset.sum_apply]
  intro h0
  apply h'
  rw [e, Matrix.det_mul, h0, mul_zero]

theorem aux_lem_10854 (b : Valuation Ω ℝ≥0) {x c : Ω} (hx : x ≠ 0) (hc : c ≠ 0) :
    aux_sym_6360 (b (x * c)) = aux_sym_6360 (b x) + aux_sym_6360 (b c) := by
  simp only [aux_sym_6360, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc))]
  ring

theorem of_valuation_matrix_lem (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (AuxNs5020 Ω F ρ)) (z y : ℝ) (h : matrixDetSubmoduleDef_4 (E.aux_sym_78 m) b d z y) :
    matrixDetSubmoduleDef_4 E b (d.image (AuxNs5020.aux_sym_78 m)) z y := by
  obtain ⟨mm, m', h1, h2, h3, h4⟩ := h
  have hmm : mm.det ≠ 0 := det_ne_zero_of_submodule_lem b.integer mm m' (fun j => h1 _ (h2 j).1) h3
  let f : (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω) := (Matrix.vecMulLinear m).restrictScalars b.integer
  refine ⟨mm * m, m' * m, ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · rw [eq_of_valuation_matrix_lem b m hm]
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    have hr : Set.range (fun j => (mm * m) j) = f '' Set.range mm := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mm j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hr, Submodule.span_image]
    exact Submodule.mem_map_of_mem (h1 v aux_sym_6589)
  · rw [eq_of_valuation_matrix_lem b m hm]
    exact ⟨m' j, (h2 j).1, rfl⟩
  · have e : E.Ξ *ᵥ (m' * m) j = (E.aux_sym_78 m).Ξ *ᵥ m' j := by
      show E.Ξ *ᵥ (m' j ᵥ* m) = (E.Ξ * mᵀ) *ᵥ m' j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [e]
    exact (h2 j).2 a
  · rw [Matrix.det_mul]
    exact mul_ne_zero h3 hm
  · rw [Matrix.det_mul, Matrix.det_mul, aux_lem_10854 b h3 hm, aux_lem_10854 b hmm hm]
    linarith

theorem of_valuation_matrix_lem_2 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (n : ℕ) (b : Valuation Ω ℝ≥0)
    (d : Finset (AuxNs5020 Ω F ρ)) (μ : aux_sym_9762 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ)
    (h : AuxNs20 t (E.aux_sym_78 m) n b d μ 𝒱 z) : AuxNs20 t E n b (d.image (AuxNs5020.aux_sym_78 m)) μ 𝒱 z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · unfold algHomDef_2
    rw [eq_of_matrix_finset_lem_3, eq_of_matrix_finset_lem_8]
    exact h2
  · rw [eq_of_matrix_finset_lem_8]
    exact h3
  · rw [eq_of_matrix_finset_lem_3]
    exact h4

end AuxNs393

open AuxNs393 in
theorem aux_sym_4835 : auxDef_10129 := by
  intro _ L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE m hm n b d y hG
  obtain ⟨⟨hadm, h_step_20624, aux_sym_5417, h_step_7720⟩, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨⟨of_matrix_det_lem_49 E m hm n d hadm, fun V hV => of_finset_lem_176 t E m hm b.1 d V (h_step_20624 V hV),
    fun V hV => of_matrix_finset_lem_2 E m d V (aux_sym_5417 V hV), alg_hom_le_of_valuation_matrix_lem t E m hm b.1 d h_step_7720⟩,
    z, μ, 𝒱, of_valuation_matrix_lem E m hm b.1 d z y hP, of_valuation_matrix_lem_2 t E m n b.1 d μ 𝒱 z hC⟩

end aux_sym_5167.AuxNs6225.AuxNs18
