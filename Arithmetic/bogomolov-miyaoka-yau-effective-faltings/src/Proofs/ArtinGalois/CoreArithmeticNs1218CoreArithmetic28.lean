import Proofs.CoreArithmetic.CoreArithmeticNs1218CoreArithmeticNe
import Proofs.PolynomialRings.CoreArithmeticNs1218ArtinGalois1026
import Proofs.CoreArithmetic.CoreArithmeticNs1218CoreArithmetic1424
import Proofs.ArtinGalois.CoreArithmeticNs1218DerivMemSubmodule
import Proofs.ArtinGalois.CoreArithmeticNs1218Submodule174
import Proofs.MatrixLinear.CoreArithmeticNs1218AuxIff352

namespace Arithmetic2.WittSubspaceNs904.CoreArithmeticNs1218

open Matrix

noncomputable def core_arithmetic_prop_lem_28 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k) ∘ₗ (δ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k K L).toLinearMap)
    fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe, smul_eq_mul]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem artin_galois_eq_lem_1222 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) (x : K) :
    core_arithmetic_prop_lem_28 φ δ x = φ (δ (algebraMap K L x)) := rfl

theorem sum_mem_lem_338 {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} (σ : Fin p → F)
    (D₀ : Fin p → Derivation k F F) (h_eq_hyp_3386 : ∀ a b, D₀ a (σ b) = if a = b then 1 else 0) {y : F}
    (hy : KaehlerDifferential.D k F y ∈ Submodule.span F (Set.range fun a => KaehlerDifferential.D k F (σ a))) :
    KaehlerDifferential.D k F y = ∑ a, D₀ a y • KaehlerDifferential.D k F (σ a) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  have hwa : ∀ b, D₀ b y = w b := by
    intro b
    have := congrArg (D₀ b).liftKaehlerDifferential hw
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, h_eq_hyp_3386, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this.symm
  rw [← hw]
  exact Finset.sum_congr rfl fun a _ => by rw [hwa]

private theorem artin_galois_eq_lem_8166 {k L : Type} [Field k] [Field L] [Algebra k L]
    (f : Ω[L⁄k] →ₗ[L] L) (δ : Derivation k L Ω[L⁄k]) (x : L) : f.compDer δ x = f (δ x) := rfl

theorem artin_galois_prop_lem_74 (hR : ArtinGaloisStruct92) {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (O : ValuationSubring K) (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E) (T : Finset K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hτ : IsTranscendenceBasis k τ) :
    ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
      (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ matrixDetDerivDef D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
        O.valuation (matrixDetDerivDef D z) ≤ O.valuation (matrixDetDerivDef D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
          (∀ i, O.valuation (z i) = 1) → O.valuation (matrixDetDerivDef D z) < O.valuation (matrixDetDerivDef D u)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set ι := algebraMap K L with hι
  obtain ⟨h_step_hyp_46056, h_step_hyp_48764⟩ := core_arithmetic_eq_lem_266 (L := L) O
  have h_lt_hyp_880 : ∀ a : k, algebraMap k L a ∈ h_step_hyp_46056 := fun a => by
    rw [IsScalarTower.algebraMap_apply k K L]; exact (h_step_hyp_48764 _).mpr (hk a)
  have hQ : ∀ q : ℚ, (q : L) ∈ h_step_hyp_46056 := fun q => by simpa using h_lt_hyp_880 (q : k)
  have h_ne_zero_hyp_738 : ∀ q : ℚ, (q : K) ∈ O := fun q => by simpa using hk (q : k)
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (y : F), y ≠ 0 → (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)),
      not_le]
  have h_step_hyp_2944 : ∀ x : K, x ≠ 0 → ι x ≠ 0 := fun x hx => (map_ne_zero ι).mpr hx
  have h_step_hyp_58714 : ∀ x : K, h_step_hyp_46056.valuation (ι x) < 1 ↔ O.valuation x < 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [key h_step_hyp_46056 _ (h_step_hyp_2944 x hx), key O _ hx, ← map_inv₀, h_step_hyp_48764]
  have hv1 : ∀ x : K, h_step_hyp_46056.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, h_step_hyp_46056.valuation_le_one_iff, O.valuation_le_one_iff, h_step_hyp_48764, h_step_hyp_58714]
  have log_height_finrank_le_lem_62 : ∀ q : ℚ, q ≠ 0 → h_step_hyp_46056.valuation (q : L) = 1 := by
    intro q hq
    refine le_antisymm ((h_step_hyp_46056.valuation_le_one_iff _).mpr (hQ q)) (not_lt.mp fun h => ?_)
    rw [key h_step_hyp_46056 _ (by exact_mod_cast hq)] at h
    exact h (by simpa using hQ q⁻¹)
  obtain ⟨l, hl, u0, h_step_hyp_5622, h_step_hyp_54496, h_ne_zero_hyp_608⟩ : ∃ l : L → ℚ, IsValNeZeroPred h_step_hyp_46056 l ∧ ∃ u0 : K, u0 ∈ E ∧ u0 ≠ 0 ∧
      ((∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1) → l (ι u0) ≠ 0) := by
    by_cases h : ∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1
    · obtain ⟨y, h_submodule_mem_hyp_62, hy0, hy1⟩ := h
      obtain ⟨l, hl, h_step_hyp_21018⟩ := core_arithmetic_ne_zero_of_val_lem h_step_hyp_46056 (h_step_hyp_2944 y hy0) (by rwa [Ne, hv1])
      exact ⟨l, hl, y, h_submodule_mem_hyp_62, hy0, fun _ => h_step_hyp_21018⟩
    · exact ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, 1, E.one_mem, one_ne_zero,
        fun h' => absurd h' h⟩
  set h_step_hyp_36816 : Fin p → L := fun a => ι (τ a : K) with h_mem_hyp_3380
  have h_step_hyp_20298 : AlgebraicIndependent k h_step_hyp_36816 :=
    hτ.1.map' (f := (IsScalarTower.toAlgHom k K L).comp E.val) ((algebraMap K L).injective.comp Subtype.val_injective)
  obtain ⟨absDef_460, hDL⟩ := schemes_curves_eq_lem_788 h_step_hyp_36816 h_step_hyp_20298
  set IsIdealExistsPred70 : IntermediateField k L := E.map (IsScalarTower.toAlgHom k K L) with h_finrank_le_hyp_168
  have h_iff_hyp_18 : ∀ y, y ∈ IsIdealExistsPred70 ↔ ∃ x ∈ E, ι x = y := fun y => by simp [h_finrank_le_hyp_168, hι]
  set g : L → Fin p → L := fun y a => absDef_460 a y / y with hg
  have matrix_linear_eq_lem_5150 : ∀ y ∈ IsIdealExistsPred70, primeDef_174 k y = ∑ a, g y a • KaehlerDifferential.D k L (h_step_hyp_36816 a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (h_iff_hyp_18 y).mp hy
    rw [primeDef_174, sum_mem_lem_338 h_step_hyp_36816 absDef_460 hDL (submodule_mem_lem_50 E τ hτ hx), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_smul, hg, hι, div_eq_inv_mul]
  obtain ⟨r, hr1, norm_le_lem_480⟩ := hR k L h_step_hyp_46056 l IsIdealExistsPred70 (T.image ι) h_lt_hyp_880 hl
  have hr0 : ∀ c, r (0, c) = (0, c) := fun c => by simpa using hr1 1 IsIdealExistsPred70.one_mem c
  set MatrixLinearSizeNs2 := T.filter (· ≠ 0) with h_step_hyp_17190
  obtain ⟨IsPolynomialRingsExistsPred146, h_mem_hyp_2608, h_step_hyp_3724⟩ := artin_galois_mem_lem_966 h_step_hyp_46056 l IsIdealExistsPred70
    (MatrixLinearSizeNs2.image fun z => r (primeDef_174 k (ι z), (l (ι z) : L))) (by
      simp only [Finset.mem_image, h_step_hyp_17190, Finset.mem_filter]
      rintro _ ⟨z, ⟨h_eq_hyp_6356, h_step_hyp_21172⟩, rfl⟩
      exact norm_le_lem_480 _ (Finset.mem_image_of_mem _ h_eq_hyp_6356) (h_step_hyp_2944 z h_step_hyp_21172))
  set Y : Finset L := IsPolynomialRingsExistsPred146 ∪ Finset.univ.image h_step_hyp_36816 ∪ {ι u0} with hY
  have hYE : ∀ y ∈ Y, y ∈ IsIdealExistsPred70 ∧ y ≠ 0 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
    rcases hy with (hy | ⟨a, rfl⟩) | rfl
    · exact h_mem_hyp_2608 hy
    · exact ⟨(h_iff_hyp_18 _).mpr ⟨_, (τ a).2, rfl⟩, h_step_hyp_20298.ne_zero a⟩
    · exact ⟨(h_iff_hyp_18 _).mpr ⟨_, h_step_hyp_5622, rfl⟩, h_step_hyp_2944 _ h_step_hyp_54496⟩
  have h_matrix_det_ne_zero_hyp : (Matrix.of fun a i => g (h_step_hyp_36816 i) a).det ≠ 0 := by
    have : (Matrix.of fun a i => g (h_step_hyp_36816 i) a) = Matrix.diagonal fun i => (h_step_hyp_36816 i)⁻¹ := by
      ext a i
      simp only [hg, of_apply, hDL, diagonal_apply]
      split_ifs with h
      · subst h; simp [div_eq_inv_mul]
      · simp
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (h_step_hyp_20298.ne_zero i)
  obtain ⟨h_step_hyp_62058, h_step_hyp_50268, h_det_le_hyp_4, h_step_hyp_41694⟩ := sum_mem_of_matrix_det_lem_6 h_step_hyp_46056 Y g
    ⟨h_step_hyp_36816, fun i => by simp [hY], h_matrix_det_ne_zero_hyp⟩
  choose! e he IsSumExistsPred28 using h_step_hyp_41694
  set G : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (h_step_hyp_62058 i) a with hG
  have h_step_hyp_40434 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr h_det_le_hyp_4)
  set κ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i => ∑ a, G⁻¹ i a • (absDef_460 a).liftKaehlerDifferential with hκ
  have h_step_hyp_60974 : ∀ i y, κ i (primeDef_174 k y) = ∑ a, G⁻¹ i a * g y a := by
    intro i y
    simp only [hκ, LinearMap.sum_apply, LinearMap.smul_apply, primeDef_174, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, hg, div_eq_inv_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_step_hyp_62420 : ∀ i j, κ i (primeDef_174 k (h_step_hyp_62058 j)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_step_hyp_60974]
    have := congrFun (congrFun h_step_hyp_40434 i) j
    simpa [Matrix.mul_apply, hG, Matrix.one_apply] using this
  have h_mem_hyp_3118 : ∀ y ∈ Y, ∀ i, κ i (primeDef_174 k y) = e y i := by
    intro y hy i
    rw [h_step_hyp_60974, IsSumExistsPred28 y hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ a, G⁻¹ i a * (e y j * g (h_step_hyp_62058 j) a) = e y j * (G⁻¹ * G) i j := by
      intro j
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hG, of_apply]; ring
    simp only [h1, h_step_hyp_40434, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hrel : ∀ y ∈ Y, primeDef_174 k y = ∑ i, e y i • primeDef_174 k (h_step_hyp_62058 i) := by
    intro y hy
    have hu : ∀ i, primeDef_174 k (h_step_hyp_62058 i) = ∑ a, g (h_step_hyp_62058 i) a • KaehlerDifferential.D k L (h_step_hyp_36816 a) :=
      fun i => matrix_linear_eq_lem_5150 _ (hYE _ (h_step_hyp_50268 i)).1
    rw [matrix_linear_eq_lem_5150 y (hYE y hy).1]
    simp_rw [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (IsSumExistsPred28 y hy) a
    simpa [Finset.sum_apply, mul_comm] using this
  have hV : ∀ y ∈ Y, h_step_hyp_46056.valuation (∑ i, e y i * (l (h_step_hyp_62058 i) : L) - l y) < 1 := by
    intro y hy
    have := val_sum_lt_lem hR h_step_hyp_46056 l h_lt_hyp_880 hl (ι := Option (Fin p)) (fun o => o.elim y h_step_hyp_62058)
      (fun o => by cases o <;> simp [(hYE _ hy).2, (hYE _ (h_step_hyp_50268 _)).2])
      (fun o => o.elim (-1) (e y)) (fun o => by cases o <;> simp [he y hy, h_step_hyp_46056.neg_mem _ h_step_hyp_46056.one_mem])
      (by simp [Fintype.sum_option, hrel y hy])
    simpa [Fintype.sum_option, sub_eq_neg_add] using this
  have h_mem_hyp_226 : ι u0 ∈ Y := by simp [hY]
  set s : L := (((l (ι u0))⁻¹ : ℚ) : L) with hs
  set ℓ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i =>
    κ i ∘ₗ (LinearMap.fst L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) -
      (s * κ i (primeDef_174 k (ι u0))) • (LinearMap.snd L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) with hℓ
  have h_mem_hyp_102 : ∀ y ∈ IsIdealExistsPred70, ∀ i, ℓ i (KaehlerDifferential.D k L y) = κ i (KaehlerDifferential.D k L y) := by
    intro y hy i
    simp [hℓ, hr1 y hy 0]
  have h_ne_zero_hyp_256 : ∀ i j, ℓ i (KaehlerDifferential.D k L (h_step_hyp_62058 j)) = if i = j then h_step_hyp_62058 j else 0 := by
    intro i j
    rw [h_mem_hyp_102 _ (hYE _ (h_step_hyp_50268 j)).1]
    have hD : KaehlerDifferential.D k L (h_step_hyp_62058 j) = h_step_hyp_62058 j • primeDef_174 k (h_step_hyp_62058 j) := by
      rw [primeDef_174, smul_smul, mul_inv_cancel₀ (hYE _ (h_step_hyp_50268 j)).2, one_smul]
    rw [hD, map_smul, h_step_hyp_62420, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hN : ∀ w ∈ IsSubmoduleValAbsLtPred k h_step_hyp_46056 l (↑IsPolynomialRingsExistsPred146 : Set L), (∀ i, κ i w.1 ∈ h_step_hyp_46056) ∧ w.2 ∈ h_step_hyp_46056 ∧
      h_step_hyp_46056.valuation (∑ i, κ i w.1 * (l (h_step_hyp_62058 i) : L) - w.2) < 1 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, ⟨h_eq_hyp_3080, hy0⟩, rfl⟩ | ⟨c, hc, rfl⟩
      · have h_mem_hyp_1570 : y ∈ Y := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp h_eq_hyp_3080))
        refine ⟨fun i => ?_, hQ _, ?_⟩
        · rw [h_mem_hyp_3118 y h_mem_hyp_1570 i]; exact he y h_mem_hyp_1570 i
        · simp only [h_mem_hyp_3118 y h_mem_hyp_1570]; exact hV y h_mem_hyp_1570
      · refine ⟨fun i => by simp, (h_step_hyp_46056.valuation_le_one_iff _).mp (le_of_lt hc), by simpa using hc⟩
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      refine ⟨fun i => by simpa using add_mem (h₁.1 i) (h₂.1 i), add_mem h₁.2.1 h₂.2.1, ?_⟩
      have : ∑ i, κ i (w₁ + w₂).1 * (l (h_step_hyp_62058 i) : L) - (w₁ + w₂).2 =
          (∑ i, κ i w₁.1 * l (h_step_hyp_62058 i) - w₁.2) + (∑ i, κ i w₂.1 * l (h_step_hyp_62058 i) - w₂.2) := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁.2.2 h₂.2.2)
    | smul a w _ h =>
      have h1 : (a • w).1 = (a : L) • w.1 := by rw [Prod.smul_fst, ← algebraMap_smul L a w.1]; rfl
      have h2 : (a • w).2 = (a : L) * w.2 := by rw [Prod.smul_snd]; rfl
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [h1, map_smul, smul_eq_mul]; exact mul_mem a.2 (h.1 i)
      · rw [h2]; exact mul_mem a.2 h.2.1
      · have : ∑ i, κ i (a • w).1 * (l (h_step_hyp_62058 i) : L) - (a • w).2 =
            (a : L) * (∑ i, κ i w.1 * l (h_step_hyp_62058 i) - w.2) := by
          simp only [h1, h2, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((h_step_hyp_46056.valuation_le_one_iff _).mpr a.2)) h.2.2
  have h_step_hyp_56602 : ∀ z i, ℓ i (primeDef_174 k (ι z)) = κ i (r (primeDef_174 k (ι z), (l (ι z) : L))).1 -
      s * κ i (primeDef_174 k (ι u0)) * ((r (primeDef_174 k (ι z), (l (ι z) : L))).2 - l (ι z)) := by
    intro z i
    have h_ne_zero_hyp_1034 : r (primeDef_174 k (ι z), 0) = r (primeDef_174 k (ι z), (l (ι z) : L)) - (0, (l (ι z) : L)) := by
      rw [← hr0, ← map_sub]; simp
    simp [hℓ, h_ne_zero_hyp_1034]
  have h_le_hyp_13008 : ∀ z ∈ MatrixLinearSizeNs2, (∀ i, κ i (r (primeDef_174 k (ι z), (l (ι z) : L))).1 ∈ h_step_hyp_46056) ∧
      (r (primeDef_174 k (ι z), (l (ι z) : L))).2 ∈ h_step_hyp_46056 ∧
      h_step_hyp_46056.valuation (∑ i, κ i (r (primeDef_174 k (ι z), (l (ι z) : L))).1 * (l (h_step_hyp_62058 i) : L) -
        (r (primeDef_174 k (ι z), (l (ι z) : L))).2) < 1 :=
    fun z hz => hN _ (h_step_hyp_3724 _ (Finset.mem_image_of_mem _ hz))
  have h_mem_hyp_1936 : ∀ z ∈ MatrixLinearSizeNs2, ∀ i, ℓ i (primeDef_174 k (ι z)) ∈ h_step_hyp_46056 := by
    intro z hz i
    obtain ⟨h1, h2, -⟩ := h_le_hyp_13008 z hz
    rw [h_step_hyp_56602]
    refine sub_mem (h1 i) (mul_mem (mul_mem (hQ _) ?_) (sub_mem h2 (hQ _)))
    rw [h_mem_hyp_3118 _ h_mem_hyp_226]; exact he _ h_mem_hyp_226 i
  have h_step_hyp_286 : l (ι u0) ≠ 0 → ∀ z ∈ MatrixLinearSizeNs2,
      h_step_hyp_46056.valuation (∑ i, ℓ i (primeDef_174 k (ι z)) * (l (h_step_hyp_62058 i) : L) - l (ι z)) < 1 := by
    intro h_le_hyp_14200 z hz
    obtain ⟨h1, h2, h3⟩ := h_le_hyp_13008 z hz
    set x := r (primeDef_174 k (ι z), (l (ι z) : L)) with hx
    have polynomial_rings_eq_lem_5442 : s * (l (ι u0) : L) = 1 := by
      rw [hs, Rat.cast_inv]; exact inv_mul_cancel₀ (by exact_mod_cast h_le_hyp_14200)
    have coreArithmeticDef_2274 : ∑ i, ℓ i (primeDef_174 k (ι z)) * (l (h_step_hyp_62058 i) : L) - l (ι z) =
        (∑ i, κ i x.1 * l (h_step_hyp_62058 i) - x.2) - s * (x.2 - l (ι z)) * (∑ i, e (ι u0) i * l (h_step_hyp_62058 i) - l (ι u0)) := by
      simp only [h_step_hyp_56602, h_mem_hyp_3118 _ h_mem_hyp_226, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ i, s * e (ι u0) i * (x.2 - l (ι z)) * (l (h_step_hyp_62058 i) : L) =
          s * (x.2 - l (ι z)) * ∑ i, e (ι u0) i * l (h_step_hyp_62058 i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      linear_combination ((l (ι z) : L) - x.2) * polynomial_rings_eq_lem_5442
    rw [coreArithmeticDef_2274]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) (hV _ h_mem_hyp_226)
    exact (h_step_hyp_46056.valuation_le_one_iff _).mpr (mul_mem (hQ _) (sub_mem h2 (hQ _)))
  set S : Finset L := MatrixLinearSizeNs2.biUnion fun z => insert (∑ i, ℓ i (primeDef_174 k (ι z)) * (l (h_step_hyp_62058 i) : L))
    (Finset.univ.image fun i => ℓ i (primeDef_174 k (ι z))) with hS
  obtain ⟨φ, hφ1, h_step_hyp_32750⟩ := val_lt_lem_66 O h_step_hyp_46056 h_step_hyp_48764 S
  have h_step_hyp_1850 : ∀ x : K, φ (ι x) = x := fun x => by
    rw [hι, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  set PolynomialRingsNs280 : Fin p → Derivation k K K := fun i => core_arithmetic_prop_lem_28 φ ((ℓ i).compDer (KaehlerDifferential.D k L)) with h_step_hyp_24056
  set D₀ : Fin p → Derivation k K K := fun a => core_arithmetic_prop_lem_28 φ (absDef_460 a) with h_eq_hyp_3386
  have hu : ∀ j, ∃ x ∈ E, ι x = h_step_hyp_62058 j := fun j => (h_iff_hyp_18 _).mp (hYE _ (h_step_hyp_50268 j)).1
  choose u h_mem_hyp_1296 h_step_hyp_36838 using hu
  have hu0 : ∀ j, u j ≠ 0 := fun j h => (hYE _ (h_step_hyp_50268 j)).2 (by rw [← h_step_hyp_36838, h, map_zero])
  have h_step_hyp_2172 : ∀ i j, PolynomialRingsNs280 i (u j) = if i = j then u j else 0 := by
    intro i j
    simp only [h_step_hyp_24056, artin_galois_eq_lem_1222, artin_galois_eq_lem_8166, ← hι, h_step_hyp_36838, h_ne_zero_hyp_256]
    split_ifs
    · rw [← h_step_hyp_36838, h_step_hyp_1850]
    · simp
  have h_step_hyp_24464 : ∀ a b, D₀ a (τ b : K) = if a = b then 1 else 0 := by
    intro a b
    simp only [h_eq_hyp_3386, artin_galois_eq_lem_1222, ← hι]
    have := hDL a b
    simp only [h_mem_hyp_3380] at this
    rw [this]
    split_ifs
    · exact hφ1
    · simp
  have hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a : K) * D₀ a (u j) := by
    intro Δ j
    have mvpoly_poly_submodule_exists_lem_6 := submodule_mem_lem_50 (L := K) E τ hτ (h_mem_hyp_1296 j)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at mvpoly_poly_submodule_exists_lem_6
    have h2 := congrArg Δ.liftKaehlerDifferential (sum_mem_lem_338 (fun a => (τ a : K)) D₀ h_step_hyp_24464 mvpoly_poly_submodule_exists_lem_6)
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, mul_comm] using h2
  obtain ⟨D, h_step_hyp_32778, h_step_hyp_36800, hDz⟩ := core_arithmetic_ne_zero_of_sum_lem (fun a => (τ a : K)) D₀ u hu0 hE PolynomialRingsNs280 h_step_hyp_2172
  have h_mem_hyp_100 : ∀ z ∈ MatrixLinearSizeNs2, ∀ i, PolynomialRingsNs280 i z / z = φ (ℓ i (primeDef_174 k (ι z))) := by
    intro z hz i
    have h_step_hyp_21172 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    simp only [h_step_hyp_24056, artin_galois_eq_lem_1222, artin_galois_eq_lem_8166, ← hι]
    have hD : KaehlerDifferential.D k L (ι z) = ι z • primeDef_174 k (ι z) := by
      rw [primeDef_174, smul_smul, mul_inv_cancel₀ (h_step_hyp_2944 z h_step_hyp_21172), one_smul]
    rw [hD, map_smul, smul_eq_mul, hι, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ h_step_hyp_21172]
  refine ⟨u, D, h_mem_hyp_1296, h_step_hyp_32778, h_step_hyp_36800, fun z hz => ?_⟩
  set A : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => PolynomialRingsNs280 a (z i) / z i with hA
  have h_step_hyp_17798 : matrixDetDerivDef PolynomialRingsNs280 z = A.det := rfl
  have h_step_hyp_18290 : ∀ a i, A a i ∈ O := by
    intro a i
    by_cases h0 : z i = 0
    · simp [hA, h0]
    · have h_eq_hyp_6356 : z i ∈ MatrixLinearSizeNs2 := Finset.mem_filter.mpr ⟨hz i, h0⟩
      simp only [hA, of_apply, h_mem_hyp_100 _ h_eq_hyp_6356]
      refine (h_step_hyp_32750 _ ?_).1 (h_mem_hyp_1936 _ h_eq_hyp_6356 a)
      simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z i, h_eq_hyp_6356, Or.inr ⟨a, rfl⟩⟩
  have hpos : 0 < O.valuation (matrixDetDerivDef D u) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_step_hyp_36800)
  rw [hDz z, map_mul]
  refine ⟨mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (h_step_hyp_17798 ▸ det_card_mem_of_submodule_matrix_lem O A h_step_hyp_18290)), fun hui hzu => ?_⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hui
  have h_le_hyp_14200 : l (ι u0) ≠ 0 := h_ne_zero_hyp_608 ⟨u i0, h_mem_hyp_1296 i0, hu0 i0, matrix_linear_eq_zero_lem_1390⟩
  have hq : (fun i => l (h_step_hyp_62058 i)) ≠ 0 := by
    intro h0
    have := hV _ h_mem_hyp_226
    simp only [show ∀ i, l (h_step_hyp_62058 i) = 0 from fun i => congrFun h0 i, Rat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_sub, Valuation.map_neg] at this
    rw [log_height_finrank_le_lem_62 _ h_le_hyp_14200] at this
    exact lt_irrefl _ this
  refine mul_lt_of_lt_one_right hpos ?_
  rw [h_step_hyp_17798]
  refine det_val_lt_of_matrix_lem O h_ne_zero_hyp_738 A h_step_hyp_18290 (fun i => l (h_step_hyp_62058 i)) hq fun j => ?_
  have h_step_hyp_21172 : z j ≠ 0 := fun h => by
    have := hzu j
    rw [h, map_zero] at this
    exact zero_ne_one this
  have h_eq_hyp_6356 : z j ∈ MatrixLinearSizeNs2 := Finset.mem_filter.mpr ⟨hz j, h_step_hyp_21172⟩
  have hsum : ∑ i, (l (h_step_hyp_62058 i) : K) * A i j = φ (∑ i, ℓ i (primeDef_174 k (ι (z j))) * (l (h_step_hyp_62058 i) : L)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, of_apply, h_mem_hyp_100 _ h_eq_hyp_6356]
    rw [mul_comm _ ((l (h_step_hyp_62058 i) : ℚ) : L), show ((l (h_step_hyp_62058 i) : ℚ) : L) = ι ((l (h_step_hyp_62058 i) : ℚ) : K) by simp [hι], hι,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hsum]
  refine (h_step_hyp_32750 _ ?_).2 ?_
  · simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨z j, h_eq_hyp_6356, Or.inl rfl⟩
  · have := h_step_hyp_286 h_le_hyp_14200 (z j) h_eq_hyp_6356
    have h_log_norm_hyp_2 : l (ι (z j)) = 0 := hl.2 _ ((hv1 _).mpr (hzu j))
    simpa [h_log_norm_hyp_2] using this

end Arithmetic2.WittSubspaceNs904.CoreArithmeticNs1218
