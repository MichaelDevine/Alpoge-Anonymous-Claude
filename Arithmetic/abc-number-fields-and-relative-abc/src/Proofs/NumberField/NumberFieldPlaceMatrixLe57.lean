import Proofs.NumberField.NumberFieldPlaceMatrix57

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs1205

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem le_of_place_lem_80 {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem le_of_place_lem_104 {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end AuxNs1205

open AuxNs1205 in
theorem aux_lem_23608 : AuxNs1205 := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := auxDef_3356 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := placeMatrixFinsetDef_2 M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact le_of_place_lem_80 (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact le_of_place_lem_104 (ha w l)
  · rintro a b ⟨h_step_22780, hao⟩ ⟨h_step_6004, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact le_of_place_lem_80 (h_step_22780 w hw l) (h_step_6004 w hw l)
    · rw [Pi.add_apply]
      exact le_of_place_lem_80 (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_step_22780, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact le_of_place_lem_104 (h_step_22780 w hw l)
    · rw [Pi.neg_apply]
      exact le_of_place_lem_104 (hao w hw k)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open scoped Classical

namespace AuxNs1375

variable {F ι : Type} [Field F] {s : ℕ}

def auxDef_9926 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem aux_eq_lem_16000 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    auxDef_9926 j a (Fin.castLE j.is_le k) = a k := by
  simp [auxDef_9926]

theorem aux_injective_lem_67 (j : Fin (s + 1)) :
    Function.Injective (auxDef_9926 (F := F) j) := by
  intro a b h
  funext k
  rw [← aux_eq_lem_16000 j a k, ← aux_eq_lem_16000 j b k, h]

theorem aux_eq_lem_4251 (j : Fin (s + 1)) (k : Fin j) :
    auxDef_9926 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [auxDef_9926, h, Pi.single_apply, Fin.ext_iff]
  · have aux_sym_8036 : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [auxDef_9926, h, aux_sym_8036]

theorem eq_of_matrix_lem_177 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ auxDef_9926 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [auxDef_9926, h]
  · intro k
    rw [aux_eq_lem_16000]

theorem eq_of_number_field_matrix_lem_7 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrixDef_315 V C j *ᵥ a = V *ᵥ (C *ᵥ auxDef_9926 j a) := by
  rw [matrixDef_315, eq_of_matrix_lem_177, mulVec_mulVec]

theorem eq_of_number_field_matrix_lem_5 [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrixDef_315 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ auxDef_9926 j a) := by
  rw [← mulVec_mulVec, eq_of_number_field_matrix_lem_7, mulVec_mulVec]

section AuxNs2209
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem iff_of_place_matrix_lem_3 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ auxDef_3356 (matrixDef_315 V C j) Φ ↔
      C *ᵥ auxDef_9926 j a ∈ auxDef_3356 V Φ := by
  simp only [auxDef_3356, Set.mem_ofPred_eq, eq_of_number_field_matrix_lem_5]

theorem eq_of_matrix_lem_544 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    placeMatrixISupDef (matrixDef_315 V C j) a = placeMatrixISupDef V (C *ᵥ auxDef_9926 j a) := by
  simp only [placeMatrixISupDef, eq_of_number_field_matrix_lem_7]

end AuxNs2209

def matrixLinearMapRingHomDef_10 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ auxDef_9926 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [auxDef_9926, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [auxDef_9926, Pi.smul_apply]
    split_ifs <;> simp

theorem eq_of_matrix_lem_74 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(matrixLinearMapRingHomDef_10 C j) = fun a => C *ᵥ auxDef_9926 j a :=
  rfl

theorem eq_of_matrix_lem_620 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ auxDef_9926 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [aux_eq_lem_4251, mulVec_single_one]
  rfl

theorem lt_of_matrix_lem_4 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ auxDef_9926 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ auxDef_9926 j _ = _
  rw [eq_of_matrix_lem_620]
  rfl

end AuxNs1375

open AuxNs1375 in
theorem aux_lem_25997 : AuxNs1375 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ auxDef_9926 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (aux_injective_lem_67 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha h_step_26873 => ?_⟩, fun k => ?_⟩
  · rw [eq_of_number_field_matrix_lem_7, eq_of_number_field_matrix_lem_7] at h
    exact hinj (hV.1 h)
  · rw [iff_of_place_matrix_lem_3, eq_of_matrix_lem_620]
    exact (hC.2 _).1
  · rw [iff_of_place_matrix_lem_3] at ha
    rw [eq_of_matrix_lem_544, eq_of_matrix_lem_544, eq_of_matrix_lem_620]
    refine (hC.2 _).2 _ ha fun hmem => h_step_26873 ?_
    have h' := Submodule.span_mono (R := F) (lt_of_matrix_lem_4 C j k) hmem
    rw [← eq_of_matrix_lem_74 (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [eq_of_matrix_lem_544, eq_of_matrix_lem_620]

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open Matrix

namespace AuxNs6600

variable {L ι : Type} {n : ℕ}

theorem eq_of_matrix_lem_698 (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem det_eq_of_matrix_lem_39 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, eq_of_matrix_lem_698]

theorem det_sum_eq_of_matrix_lem_8 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, det_eq_of_matrix_lem_39] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end AuxNs6600

theorem aux_lem_24620 : AuxNs6600 := by
  intro L ι _ _ _ w n M ⟨τ₀, h_step_13602⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have aux_sym_6395 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact h_step_13602 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, aux_sym_6395, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, AuxNs6600.det_sum_eq_of_matrix_lem_8 M τ aux_sym_6395 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos aux_sym_6395)).mpr (hτ _)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open aux_sym_5167.AuxNs191.AuxNs380 (auxDef_10532 aux_eq_lem_2614)
open scoped Classical

namespace AuxNs2218

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev placeComplexDef : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def auxDef_6841 (x : placeComplexDef F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def linearMapComplexDef_42 : (index F × Fin n → ℝ) ≃ₗ[ℝ] placeComplexDef F n where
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

end
