import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open aux_sym_5167.AuxNs191.AuxNs380 (auxDef_10532 aux_eq_lem_2614)
open scoped Classical

namespace AuxNs2218

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev placeComplexDef : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) × ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def auxDef_6841 (x : placeComplexDef F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def linearMapComplexDef_42 : (index F × Fin n → ℝ) ≃ₗ[ℝ] placeComplexDef F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k => ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := auxDef_6841 F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [auxDef_6841]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [auxDef_6841]

variable {F n}

def linearMapDef_40 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    placeComplexDef F n →ₗ[ℝ] placeComplexDef F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem place_det_of_matrix_lem (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (linearMapDef_40 G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [linearMapDef_40, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def placeMatrixLinearMapDef_2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((linearMapComplexDef_42 F n).symm.toLinearMap ∘ₗ linearMapDef_40 G ∘ₗ
    (linearMapComplexDef_42 F n).toLinearMap)

theorem place_det_eq_of_matrix_lem (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(placeMatrixLinearMapDef_2 G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (linearMapDef_40 G) (linearMapComplexDef_42 F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [placeMatrixLinearMapDef_2, LinearMap.det_toMatrix', h, place_det_of_matrix_lem, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem aux_lem_2865 (z : Fin n → F) :
    linearMapComplexDef_42 F n (auxDef_10532 F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [linearMapComplexDef_42, aux_eq_lem_2614, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [linearMapComplexDef_42, aux_eq_lem_2614, mixedEmbedding_apply_isComplex]

theorem eq_of_place_matrix_lem_2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    placeMatrixLinearMapDef_2 G *ᵥ auxDef_10532 F n z = auxDef_6841 F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [placeMatrixLinearMapDef_2, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, aux_lem_2865]
  change auxDef_6841 F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [linearMapDef_40, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [linearMapDef_40, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end AuxNs2218

open AuxNs2218 in
theorem aux_lem_26236 : AuxNs2218 := by
  intro F _ _ n G
  refine ⟨placeMatrixLinearMapDef_2 G, (place_det_eq_of_matrix_lem G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [eq_of_place_matrix_lem_2] at h
    simp only [auxDef_6841] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [eq_of_place_matrix_lem_2] at h0 h1
    simp only [auxDef_6841, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end aux_sym_5167.AuxNs1036
