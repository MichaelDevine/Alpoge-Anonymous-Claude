import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs180

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem witt_subspace_le_of_fin_place_lem_82 {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem witt_subspace_le_of_fin_place_lem_108 {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end WittSubspaceNs180

open WittSubspaceNs180 in
theorem witt_subspace_eq_lem_2536 : WittSubspaceNs180 := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := coreArithmeticDef_724 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := finPlaceMatrixDef M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact witt_subspace_le_of_fin_place_lem_82 (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact witt_subspace_le_of_fin_place_lem_108 (ha w l)
  · rintro a b ⟨h_step_hyp_25766, hao⟩ ⟨h_step_hyp_6868, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact witt_subspace_le_of_fin_place_lem_82 (h_step_hyp_25766 w hw l) (h_step_hyp_6868 w hw l)
    · rw [Pi.add_apply]
      exact witt_subspace_le_of_fin_place_lem_82 (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_step_hyp_25766, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact witt_subspace_le_of_fin_place_lem_108 (h_step_hyp_25766 w hw l)
    · rw [Pi.neg_apply]
      exact witt_subspace_le_of_fin_place_lem_108 (hao w hw k)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace WittSubspaceNs212

variable {F ι : Type} [Field F] {s : ℕ}

def IsWittSubspaceLtPred40 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem witt_subspace_eq_lem_3446 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    IsWittSubspaceLtPred40 j a (Fin.castLE j.is_le k) = a k := by
  simp [IsWittSubspaceLtPred40]

theorem inj_prop_lem_32 (j : Fin (s + 1)) :
    Function.Injective (IsWittSubspaceLtPred40 (F := F) j) := by
  intro a b h
  funext k
  rw [← witt_subspace_eq_lem_3446 j a k, ← witt_subspace_eq_lem_3446 j b k, h]

theorem witt_subspace_prop_lem_232 (j : Fin (s + 1)) (k : Fin j) :
    IsWittSubspaceLtPred40 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [IsWittSubspaceLtPred40, h, Pi.single_apply, Fin.ext_iff]
  · have coeff_ne_zero_of_val_lem : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [IsWittSubspaceLtPred40, h, coeff_ne_zero_of_val_lem]

theorem witt_subspace_eq_of_matrix_lem_30 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ IsWittSubspaceLtPred40 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [IsWittSubspaceLtPred40, h]
  · intro k
    rw [witt_subspace_eq_lem_3446]

theorem witt_subspace_eq_of_matrix_lem_76 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrixMatrixDef_268 V C j *ᵥ a = V *ᵥ (C *ᵥ IsWittSubspaceLtPred40 j a) := by
  rw [matrixMatrixDef_268, witt_subspace_eq_of_matrix_lem_30, mulVec_mulVec]

theorem witt_subspace_eq_of_matrix_lem_58 [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrixMatrixDef_268 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ IsWittSubspaceLtPred40 j a) := by
  rw [← mulVec_mulVec, witt_subspace_eq_of_matrix_lem_76, mulVec_mulVec]

section WittSubspaceNs360
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem witt_subspace_iff_of_fin_place_matrix_lem_4 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ coreArithmeticDef_724 (matrixMatrixDef_268 V C j) Φ ↔
      C *ᵥ IsWittSubspaceLtPred40 j a ∈ coreArithmeticDef_724 V Φ := by
  simp only [coreArithmeticDef_724, Set.mem_ofPred_eq, witt_subspace_eq_of_matrix_lem_58]

theorem witt_subspace_eq_of_matrix_lem_84 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    infPlaceFinPlaceMatrixDef (matrixMatrixDef_268 V C j) a = infPlaceFinPlaceMatrixDef V (C *ᵥ IsWittSubspaceLtPred40 j a) := by
  simp only [infPlaceFinPlaceMatrixDef, witt_subspace_eq_of_matrix_lem_76]

end WittSubspaceNs360

def matrixDef_512 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ IsWittSubspaceLtPred40 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [IsWittSubspaceLtPred40, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [IsWittSubspaceLtPred40, Pi.smul_apply]
    split_ifs <;> simp

theorem witt_subspace_eq_of_matrix_lem_12 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(matrixDef_512 C j) = fun a => C *ᵥ IsWittSubspaceLtPred40 j a :=
  rfl

theorem witt_subspace_eq_of_matrix_lem_94 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ IsWittSubspaceLtPred40 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [witt_subspace_prop_lem_232, mulVec_single_one]
  rfl

theorem abs_lt_of_matrix_lem (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ IsWittSubspaceLtPred40 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ IsWittSubspaceLtPred40 j _ = _
  rw [witt_subspace_eq_of_matrix_lem_94]
  rfl

end WittSubspaceNs212

open WittSubspaceNs212 in
theorem inj_eq_lem_432 : WittSubspaceNs212 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ IsWittSubspaceLtPred40 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (inj_prop_lem_32 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha h_mem_hyp_2074 => ?_⟩, fun k => ?_⟩
  · rw [witt_subspace_eq_of_matrix_lem_76, witt_subspace_eq_of_matrix_lem_76] at h
    exact hinj (hV.1 h)
  · rw [witt_subspace_iff_of_fin_place_matrix_lem_4, witt_subspace_eq_of_matrix_lem_94]
    exact (hC.2 _).1
  · rw [witt_subspace_iff_of_fin_place_matrix_lem_4] at ha
    rw [witt_subspace_eq_of_matrix_lem_84, witt_subspace_eq_of_matrix_lem_84, witt_subspace_eq_of_matrix_lem_94]
    refine (hC.2 _).2 _ ha fun hmem => h_mem_hyp_2074 ?_
    have h' := Submodule.span_mono (R := F) (abs_lt_of_matrix_lem C j k) hmem
    rw [← witt_subspace_eq_of_matrix_lem_12 (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [witt_subspace_eq_of_matrix_lem_84, witt_subspace_eq_of_matrix_lem_94]

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open Matrix

namespace CoreArithmeticNs3836

variable {L ι : Type} {n : ℕ}

theorem core_arithmetic_eq_of_matrix_lem_660 (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem det_eq_of_matrix_lem_212 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, core_arithmetic_eq_of_matrix_lem_660]

theorem det_sum_eq_of_matrix_lem_12 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, det_eq_of_matrix_lem_212] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end CoreArithmeticNs3836

theorem core_arithmetic_eq_lem_18948 : CoreArithmeticNs3836 := by
  intro L ι _ _ _ w n M ⟨τ₀, h_step_hyp_15398⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have diff_det_eq_of_matrix_lem_6 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact h_step_hyp_15398 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, diff_det_eq_of_matrix_lem_6, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, CoreArithmeticNs3836.det_sum_eq_of_matrix_lem_12 M τ diff_det_eq_of_matrix_lem_6 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos diff_det_eq_of_matrix_lem_6)).mpr (hτ _)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open Arithmetic2.Roth.Subspace2 (wittSubspaceDef_798 witt_subspace_eq_lem_494)
open scoped Classical

namespace WittSubspaceNs364

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev InfPlaceAbsStruct : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def absDef_288 (x : InfPlaceAbsStruct F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def wittSubspaceDef_856 : (index F × Fin n → ℝ) ≃ₗ[ℝ] InfPlaceAbsStruct F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k =>
      ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := absDef_288 F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [absDef_288]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [absDef_288]

variable {F n}

def infPlaceMatrixDef_4 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    InfPlaceAbsStruct F n →ₗ[ℝ] InfPlaceAbsStruct F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem inf_place_det_prop_of_matrix_lem_2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (infPlaceMatrixDef_4 G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [infPlaceMatrixDef_4, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def matrixInfPlaceMatrixDef (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((wittSubspaceDef_856 F n).symm.toLinearMap ∘ₗ infPlaceMatrixDef_4 G ∘ₗ
    (wittSubspaceDef_856 F n).toLinearMap)

theorem inf_place_det_prop_of_matrix_lem (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(matrixInfPlaceMatrixDef G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (infPlaceMatrixDef_4 G) (wittSubspaceDef_856 F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [matrixInfPlaceMatrixDef, LinearMap.det_toMatrix', h, inf_place_det_prop_of_matrix_lem_2, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem witt_subspace_eq_lem_282 (z : Fin n → F) :
    wittSubspaceDef_856 F n (wittSubspaceDef_798 F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [wittSubspaceDef_856, witt_subspace_eq_lem_494, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [wittSubspaceDef_856, witt_subspace_eq_lem_494, mixedEmbedding_apply_isComplex]

theorem witt_subspace_eq_of_inf_place_matrix_lem (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    matrixInfPlaceMatrixDef G *ᵥ wittSubspaceDef_798 F n z = absDef_288 F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [matrixInfPlaceMatrixDef, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, witt_subspace_eq_lem_282]
  change absDef_288 F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [infPlaceMatrixDef_4, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [infPlaceMatrixDef_4, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end WittSubspaceNs364

open WittSubspaceNs364 in
theorem witt_subspace_eq_lem_2778 : WittSubspaceNs364 := by
  intro F _ _ n G
  refine ⟨matrixInfPlaceMatrixDef G, (inf_place_det_prop_of_matrix_lem G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [witt_subspace_eq_of_inf_place_matrix_lem] at h
    simp only [absDef_288] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [witt_subspace_eq_of_inf_place_matrix_lem] at h0 h1
    simp only [absDef_288, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end Arithmetic2.FixedDegree

end
