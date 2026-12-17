import Proofs.Valuation.ValuationDerivationMatrixNeZero
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler3
import Proofs.General.AlgHomSubring
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem3
import Proofs.IntermediateField.IntermediateFieldValuationSubmodule
import Proofs.Valuation.ValuationSubmoduleLinIndepIff

namespace aux_sym_5167.AuxNs5216.AuxNs2191

open Matrix

noncomputable def aux_sym_188 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k) ∘ₗ (δ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k K L).toLinearMap)
    fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe, smul_eq_mul]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem alg_hom_eq_of_derivation_linear_map_lem {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) (x : K) :
    aux_sym_188 φ δ x = φ (δ (algebraMap K L x)) := rfl

theorem sum_eq_lem_127 {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} (σ : Fin p → F)
    (D₀ : Fin p → Derivation k F F) (h_step_19176 : ∀ a b, D₀ a (σ b) = if a = b then 1 else 0) {y : F}
    (hy : KaehlerDifferential.D k F y ∈ Submodule.span F (Set.range fun a => KaehlerDifferential.D k F (σ a))) :
    KaehlerDifferential.D k F y = ∑ a, D₀ a y • KaehlerDifferential.D k F (σ a) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  have hwa : ∀ b, D₀ b y = w b := by
    intro b
    have := congrArg (D₀ b).liftKaehlerDifferential hw
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, h_step_19176, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this.symm
  rw [← hw]
  exact Finset.sum_congr rfl fun a _ => by rw [hwa]

private theorem eq_of_derivation_linear_map_lem {k L : Type} [Field k] [Field L] [Algebra k L]
    (f : Ω[L⁄k] →ₗ[L] L) (δ : Derivation k L Ω[L⁄k]) (x : L) : f.compDer δ x = f (δ x) := rfl

theorem derivation_ne_zero_of_intermediate_field_alg_hom_lem (hR : auxDef_1888) {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (O : ValuationSubring K) (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E) (T : Finset K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hτ : IsTranscendenceBasis k τ) :
    ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
      (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ aux_sym_343 D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
        O.valuation (aux_sym_343 D z) ≤ O.valuation (aux_sym_343 D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
          (∀ i, O.valuation (z i) = 1) → O.valuation (aux_sym_343 D z) < O.valuation (aux_sym_343 D u)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set ι := algebraMap K L with hι
  obtain ⟨h_step_40655, h_step_43160⟩ := aux_lem_544 (L := L) O
  have h_step_22207 : ∀ a : k, algebraMap k L a ∈ h_step_40655 := fun a => by
    rw [IsScalarTower.algebraMap_apply k K L]; exact (h_step_43160 _).mpr (hk a)
  have hQ : ∀ q : ℚ, (q : L) ∈ h_step_40655 := fun q => by simpa using h_step_22207 (q : k)
  have h_step_21179 : ∀ q : ℚ, (q : K) ∈ O := fun q => by simpa using hk (q : k)
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (y : F), y ≠ 0 → (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)),
      not_le]
  have h_step_2545 : ∀ x : K, x ≠ 0 → ι x ≠ 0 := fun x hx => (map_ne_zero ι).mpr hx
  have h_step_51978 : ∀ x : K, h_step_40655.valuation (ι x) < 1 ↔ O.valuation x < 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [key h_step_40655 _ (h_step_2545 x hx), key O _ hx, ← map_inv₀, h_step_43160]
  have hv1 : ∀ x : K, h_step_40655.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, h_step_40655.valuation_le_one_iff, O.valuation_le_one_iff, h_step_43160, h_step_51978]
  have aux_sym_8683 : ∀ q : ℚ, q ≠ 0 → h_step_40655.valuation (q : L) = 1 := by
    intro q hq
    refine le_antisymm ((h_step_40655.valuation_le_one_iff _).mpr (hQ q)) (not_lt.mp fun h => ?_)
    rw [key h_step_40655 _ (by exact_mod_cast hq)] at h
    exact h (by simpa using hQ q⁻¹)
  obtain ⟨l, hl, u0, h_step_4922, h_step_48258, h_step_17229⟩ : ∃ l : L → ℚ, auxDef_725 h_step_40655 l ∧ ∃ u0 : K, u0 ∈ E ∧ u0 ≠ 0 ∧
      ((∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1) → l (ι u0) ≠ 0) := by
    by_cases h : ∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1
    · obtain ⟨y, h_step_40408, hy0, hy1⟩ := h
      obtain ⟨l, hl, h_step_18595⟩ := aux_lem_18932 h_step_40655 (h_step_2545 y hy0) (by rwa [Ne, hv1])
      exact ⟨l, hl, y, h_step_40408, hy0, fun _ => h_step_18595⟩
    · exact ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, 1, E.one_mem, one_ne_zero,
        fun h' => absurd h' h⟩
  set h_step_32496 : Fin p → L := fun a => ι (τ a : K) with h_step_44041
  have h_step_17953 : AlgebraicIndependent k h_step_32496 :=
    hτ.1.map' (f := (IsScalarTower.toAlgHom k K L).comp E.val) ((algebraMap K L).injective.comp Subtype.val_injective)
  obtain ⟨aux_sym_8582, hDL⟩ := derivation_eq_lem_12 h_step_32496 h_step_17953
  set aux_sym_8539 : IntermediateField k L := E.map (IsScalarTower.toAlgHom k K L) with h_step_54773
  have h_step_5359 : ∀ y, y ∈ aux_sym_8539 ↔ ∃ x ∈ E, ι x = y := fun y => by simp [h_step_54773, hι]
  set g : L → Fin p → L := fun y a => aux_sym_8582 a y / y with hg
  have aux_sym_4200 : ∀ y ∈ aux_sym_8539, aux_sym_7139 k y = ∑ a, g y a • KaehlerDifferential.D k L (h_step_32496 a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (h_step_5359 y).mp hy
    rw [aux_sym_7139, sum_eq_lem_127 h_step_32496 aux_sym_8582 hDL (kaehler_submodule_mem_lem E τ hτ hx), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_smul, hg, hι, div_eq_inv_mul]
  obtain ⟨r, hr1, aux_sym_4352⟩ := hR k L h_step_40655 l aux_sym_8539 (T.image ι) h_step_22207 hl
  have hr0 : ∀ c, r (0, c) = (0, c) := fun c => by simpa using hr1 1 aux_sym_8539.one_mem c
  set aux_sym_7292 := T.filter (· ≠ 0) with h_step_15173
  obtain ⟨aux_sym_3415, h_step_33655, h_step_3276⟩ := finset_mem_lem_22 h_step_40655 l aux_sym_8539
    (aux_sym_7292.image fun z => r (aux_sym_7139 k (ι z), (l (ι z) : L))) (by
      simp only [Finset.mem_image, h_step_15173, Finset.mem_filter]
      rintro _ ⟨z, ⟨h_step_36618, h_step_18726⟩, rfl⟩
      exact aux_sym_4352 _ (Finset.mem_image_of_mem _ h_step_36618) (h_step_2545 z h_step_18726))
  set Y : Finset L := aux_sym_3415 ∪ Finset.univ.image h_step_32496 ∪ {ι u0} with hY
  have hYE : ∀ y ∈ Y, y ∈ aux_sym_8539 ∧ y ≠ 0 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
    rcases hy with (hy | ⟨a, rfl⟩) | rfl
    · exact h_step_33655 hy
    · exact ⟨(h_step_5359 _).mpr ⟨_, (τ a).2, rfl⟩, h_step_17953.ne_zero a⟩
    · exact ⟨(h_step_5359 _).mpr ⟨_, h_step_4922, rfl⟩, h_step_2545 _ h_step_48258⟩
  have h_step_2503 : (Matrix.of fun a i => g (h_step_32496 i) a).det ≠ 0 := by
    have : (Matrix.of fun a i => g (h_step_32496 i) a) = Matrix.diagonal fun i => (h_step_32496 i)⁻¹ := by
      ext a i
      simp only [hg, of_apply, hDL, diagonal_apply]
      split_ifs with h
      · subst h; simp [div_eq_inv_mul]
      · simp
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (h_step_17953.ne_zero i)
  obtain ⟨h_step_54936, h_step_44494, h_step_23295, h_step_36781⟩ := matrix_det_ne_zero_of_finset_lem_2 h_step_40655 Y g
    ⟨h_step_32496, fun i => by simp [hY], h_step_2503⟩
  choose! e he aux_sym_1561 using h_step_36781
  set G : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (h_step_54936 i) a with hG
  have h_step_35702 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr h_step_23295)
  set κ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i => ∑ a, G⁻¹ i a • (aux_sym_8582 a).liftKaehlerDifferential with hκ
  have h_step_53948 : ∀ i y, κ i (aux_sym_7139 k y) = ∑ a, G⁻¹ i a * g y a := by
    intro i y
    simp only [hκ, LinearMap.sum_apply, LinearMap.smul_apply, aux_sym_7139, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, hg, div_eq_inv_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_step_55264 : ∀ i j, κ i (aux_sym_7139 k (h_step_54936 j)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_step_53948]
    have := congrFun (congrFun h_step_35702 i) j
    simpa [Matrix.mul_apply, hG, Matrix.one_apply] using this
  have h_step_40369 : ∀ y ∈ Y, ∀ i, κ i (aux_sym_7139 k y) = e y i := by
    intro y hy i
    rw [h_step_53948, aux_sym_1561 y hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ a, G⁻¹ i a * (e y j * g (h_step_54936 j) a) = e y j * (G⁻¹ * G) i j := by
      intro j
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hG, of_apply]; ring
    simp only [h1, h_step_35702, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hrel : ∀ y ∈ Y, aux_sym_7139 k y = ∑ i, e y i • aux_sym_7139 k (h_step_54936 i) := by
    intro y hy
    have hu : ∀ i, aux_sym_7139 k (h_step_54936 i) = ∑ a, g (h_step_54936 i) a • KaehlerDifferential.D k L (h_step_32496 a) :=
      fun i => aux_sym_4200 _ (hYE _ (h_step_44494 i)).1
    rw [aux_sym_4200 y (hYE y hy).1]
    simp_rw [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (aux_sym_1561 y hy) a
    simpa [Finset.sum_apply, mul_comm] using this
  have hV : ∀ y ∈ Y, h_step_40655.valuation (∑ i, e y i * (l (h_step_54936 i) : L) - l y) < 1 := by
    intro y hy
    have := sum_lt_of_alg_hom_lem hR h_step_40655 l h_step_22207 hl (ι := Option (Fin p)) (fun o => o.elim y h_step_54936)
      (fun o => by cases o <;> simp [(hYE _ hy).2, (hYE _ (h_step_44494 _)).2])
      (fun o => o.elim (-1) (e y)) (fun o => by cases o <;> simp [he y hy, h_step_40655.neg_mem _ h_step_40655.one_mem])
      (by simp [Fintype.sum_option, hrel y hy])
    simpa [Fintype.sum_option, sub_eq_neg_add] using this
  have h_step_2508 : ι u0 ∈ Y := by simp [hY]
  set s : L := (((l (ι u0))⁻¹ : ℚ) : L) with hs
  set ℓ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i =>
    κ i ∘ₗ (LinearMap.fst L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) -
      (s * κ i (aux_sym_7139 k (ι u0))) • (LinearMap.snd L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) with hℓ
  have h_step_1156 : ∀ y ∈ aux_sym_8539, ∀ i, ℓ i (KaehlerDifferential.D k L y) = κ i (KaehlerDifferential.D k L y) := by
    intro y hy i
    simp [hℓ, hr1 y hy 0]
  have h_step_7696 : ∀ i j, ℓ i (KaehlerDifferential.D k L (h_step_54936 j)) = if i = j then h_step_54936 j else 0 := by
    intro i j
    rw [h_step_1156 _ (hYE _ (h_step_44494 j)).1]
    have hD : KaehlerDifferential.D k L (h_step_54936 j) = h_step_54936 j • aux_sym_7139 k (h_step_54936 j) := by
      rw [aux_sym_7139, smul_smul, mul_inv_cancel₀ (hYE _ (h_step_44494 j)).2, one_smul]
    rw [hD, map_smul, h_step_55264, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hN : ∀ w ∈ submoduleDef_122 k h_step_40655 l (↑aux_sym_3415 : Set L), (∀ i, κ i w.1 ∈ h_step_40655) ∧ w.2 ∈ h_step_40655 ∧
      h_step_40655.valuation (∑ i, κ i w.1 * (l (h_step_54936 i) : L) - w.2) < 1 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, ⟨h_step_17675, hy0⟩, rfl⟩ | ⟨c, hc, rfl⟩
      · have h_step_19521 : y ∈ Y := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp h_step_17675))
        refine ⟨fun i => ?_, hQ _, ?_⟩
        · rw [h_step_40369 y h_step_19521 i]; exact he y h_step_19521 i
        · simp only [h_step_40369 y h_step_19521]; exact hV y h_step_19521
      · refine ⟨fun i => by simp, (h_step_40655.valuation_le_one_iff _).mp (le_of_lt hc), by simpa using hc⟩
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      refine ⟨fun i => by simpa using add_mem (h₁.1 i) (h₂.1 i), add_mem h₁.2.1 h₂.2.1, ?_⟩
      have : ∑ i, κ i (w₁ + w₂).1 * (l (h_step_54936 i) : L) - (w₁ + w₂).2 =
          (∑ i, κ i w₁.1 * l (h_step_54936 i) - w₁.2) + (∑ i, κ i w₂.1 * l (h_step_54936 i) - w₂.2) := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁.2.2 h₂.2.2)
    | smul a w _ h =>
      have h1 : (a • w).1 = (a : L) • w.1 := by rw [Prod.smul_fst, ← algebraMap_smul L a w.1]; rfl
      have h2 : (a • w).2 = (a : L) * w.2 := by rw [Prod.smul_snd]; rfl
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [h1, map_smul, smul_eq_mul]; exact mul_mem a.2 (h.1 i)
      · rw [h2]; exact mul_mem a.2 h.2.1
      · have : ∑ i, κ i (a • w).1 * (l (h_step_54936 i) : L) - (a • w).2 =
            (a : L) * (∑ i, κ i w.1 * l (h_step_54936 i) - w.2) := by
          simp only [h1, h2, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((h_step_40655.valuation_le_one_iff _).mpr a.2)) h.2.2
  have h_step_50103 : ∀ z i, ℓ i (aux_sym_7139 k (ι z)) = κ i (r (aux_sym_7139 k (ι z), (l (ι z) : L))).1 -
      s * κ i (aux_sym_7139 k (ι u0)) * ((r (aux_sym_7139 k (ι z), (l (ι z) : L))).2 - l (ι z)) := by
    intro z i
    have h_step_28515 : r (aux_sym_7139 k (ι z), 0) = r (aux_sym_7139 k (ι z), (l (ι z) : L)) - (0, (l (ι z) : L)) := by
      rw [← hr0, ← map_sub]; simp
    simp [hℓ, h_step_28515]
  have h_step_46842 : ∀ z ∈ aux_sym_7292, (∀ i, κ i (r (aux_sym_7139 k (ι z), (l (ι z) : L))).1 ∈ h_step_40655) ∧
      (r (aux_sym_7139 k (ι z), (l (ι z) : L))).2 ∈ h_step_40655 ∧
      h_step_40655.valuation (∑ i, κ i (r (aux_sym_7139 k (ι z), (l (ι z) : L))).1 * (l (h_step_54936 i) : L) -
        (r (aux_sym_7139 k (ι z), (l (ι z) : L))).2) < 1 :=
    fun z hz => hN _ (h_step_3276 _ (Finset.mem_image_of_mem _ hz))
  have h_step_24694 : ∀ z ∈ aux_sym_7292, ∀ i, ℓ i (aux_sym_7139 k (ι z)) ∈ h_step_40655 := by
    intro z hz i
    obtain ⟨h1, h2, -⟩ := h_step_46842 z hz
    rw [h_step_50103]
    refine sub_mem (h1 i) (mul_mem (mul_mem (hQ _) ?_) (sub_mem h2 (hQ _)))
    rw [h_step_40369 _ h_step_2508]; exact he _ h_step_2508 i
  have h_step_226 : l (ι u0) ≠ 0 → ∀ z ∈ aux_sym_7292,
      h_step_40655.valuation (∑ i, ℓ i (aux_sym_7139 k (ι z)) * (l (h_step_54936 i) : L) - l (ι z)) < 1 := by
    intro h_step_51346 z hz
    obtain ⟨h1, h2, h3⟩ := h_step_46842 z hz
    set x := r (aux_sym_7139 k (ι z), (l (ι z) : L)) with hx
    have aux_sym_8119 : s * (l (ι u0) : L) = 1 := by
      rw [hs, Rat.cast_inv]; exact inv_mul_cancel₀ (by exact_mod_cast h_step_51346)
    have aux_sym_8526 : ∑ i, ℓ i (aux_sym_7139 k (ι z)) * (l (h_step_54936 i) : L) - l (ι z) =
        (∑ i, κ i x.1 * l (h_step_54936 i) - x.2) - s * (x.2 - l (ι z)) * (∑ i, e (ι u0) i * l (h_step_54936 i) - l (ι u0)) := by
      simp only [h_step_50103, h_step_40369 _ h_step_2508, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ i, s * e (ι u0) i * (x.2 - l (ι z)) * (l (h_step_54936 i) : L) =
          s * (x.2 - l (ι z)) * ∑ i, e (ι u0) i * l (h_step_54936 i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      linear_combination ((l (ι z) : L) - x.2) * aux_sym_8119
    rw [aux_sym_8526]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) (hV _ h_step_2508)
    exact (h_step_40655.valuation_le_one_iff _).mpr (mul_mem (hQ _) (sub_mem h2 (hQ _)))
  set S : Finset L := aux_sym_7292.biUnion fun z => insert (∑ i, ℓ i (aux_sym_7139 k (ι z)) * (l (h_step_54936 i) : L))
    (Finset.univ.image fun i => ℓ i (aux_sym_7139 k (ι z))) with hS
  obtain ⟨φ, hφ1, h_step_28861⟩ := aux_lem_6980 O h_step_40655 h_step_43160 S
  have h_step_1607 : ∀ x : K, φ (ι x) = x := fun x => by
    rw [hι, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  set AuxStruct54 : Fin p → Derivation k K K := fun i => aux_sym_188 φ ((ℓ i).compDer (KaehlerDifferential.D k L)) with h_step_21322
  set D₀ : Fin p → Derivation k K K := fun a => aux_sym_188 φ (aux_sym_8582 a) with h_step_19176
  have hu : ∀ j, ∃ x ∈ E, ι x = h_step_54936 j := fun j => (h_step_5359 _).mp (hYE _ (h_step_44494 j)).1
  choose u h_step_15817 h_step_32516 using hu
  have hu0 : ∀ j, u j ≠ 0 := fun j h => (hYE _ (h_step_44494 j)).2 (by rw [← h_step_32516, h, map_zero])
  have h_step_1874 : ∀ i j, AuxStruct54 i (u j) = if i = j then u j else 0 := by
    intro i j
    simp only [h_step_21322, alg_hom_eq_of_derivation_linear_map_lem, eq_of_derivation_linear_map_lem, ← hι, h_step_32516, h_step_7696]
    split_ifs
    · rw [← h_step_32516, h_step_1607]
    · simp
  have h_step_21667 : ∀ a b, D₀ a (τ b : K) = if a = b then 1 else 0 := by
    intro a b
    simp only [h_step_19176, alg_hom_eq_of_derivation_linear_map_lem, ← hι]
    have := hDL a b
    simp only [h_step_44041] at this
    rw [this]
    split_ifs
    · exact hφ1
    · simp
  have hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a : K) * D₀ a (u j) := by
    intro Δ j
    have aux_sym_2720 := kaehler_submodule_mem_lem (L := K) E τ hτ (h_step_15817 j)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at aux_sym_2720
    have h2 := congrArg Δ.liftKaehlerDifferential (sum_eq_lem_127 (fun a => (τ a : K)) D₀ h_step_21667 aux_sym_2720)
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, mul_comm] using h2
  obtain ⟨D, h_step_28888, h_step_32482, hDz⟩ := derivation_ne_zero_of_sum_lem (fun a => (τ a : K)) D₀ u hu0 hE AuxStruct54 h_step_1874
  have h_step_1149 : ∀ z ∈ aux_sym_7292, ∀ i, AuxStruct54 i z / z = φ (ℓ i (aux_sym_7139 k (ι z))) := by
    intro z hz i
    have h_step_18726 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    simp only [h_step_21322, alg_hom_eq_of_derivation_linear_map_lem, eq_of_derivation_linear_map_lem, ← hι]
    have hD : KaehlerDifferential.D k L (ι z) = ι z • aux_sym_7139 k (ι z) := by
      rw [aux_sym_7139, smul_smul, mul_inv_cancel₀ (h_step_2545 z h_step_18726), one_smul]
    rw [hD, map_smul, smul_eq_mul, hι, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ h_step_18726]
  refine ⟨u, D, h_step_15817, h_step_28888, h_step_32482, fun z hz => ?_⟩
  set A : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => AuxStruct54 a (z i) / z i with hA
  have h_step_15700 : aux_sym_343 AuxStruct54 z = A.det := rfl
  have h_step_16159 : ∀ a i, A a i ∈ O := by
    intro a i
    by_cases h0 : z i = 0
    · simp [hA, h0]
    · have h_step_36618 : z i ∈ aux_sym_7292 := Finset.mem_filter.mpr ⟨hz i, h0⟩
      simp only [hA, of_apply, h_step_1149 _ h_step_36618]
      refine (h_step_28861 _ ?_).1 (h_step_24694 _ h_step_36618 a)
      simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z i, h_step_36618, Or.inr ⟨a, rfl⟩⟩
  have hpos : 0 < O.valuation (aux_sym_343 D u) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_step_32482)
  rw [hDz z, map_mul]
  refine ⟨mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (h_step_15700 ▸ det_lem_55 O A h_step_16159)), fun hui hzu => ?_⟩
  obtain ⟨i0, aux_sym_8999⟩ := hui
  have h_step_51346 : l (ι u0) ≠ 0 := h_step_17229 ⟨u i0, h_step_15817 i0, hu0 i0, aux_sym_8999⟩
  have hq : (fun i => l (h_step_54936 i)) ≠ 0 := by
    intro h0
    have := hV _ h_step_2508
    simp only [show ∀ i, l (h_step_54936 i) = 0 from fun i => congrFun h0 i, Rat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_sub, Valuation.map_neg] at this
    rw [aux_sym_8683 _ h_step_51346] at this
    exact lt_irrefl _ this
  refine mul_lt_of_lt_one_right hpos ?_
  rw [h_step_15700]
  refine det_lt_of_matrix_sum_lem O h_step_21179 A h_step_16159 (fun i => l (h_step_54936 i)) hq fun j => ?_
  have h_step_18726 : z j ≠ 0 := fun h => by
    have := hzu j
    rw [h, map_zero] at this
    exact zero_ne_one this
  have h_step_36618 : z j ∈ aux_sym_7292 := Finset.mem_filter.mpr ⟨hz j, h_step_18726⟩
  have hsum : ∑ i, (l (h_step_54936 i) : K) * A i j = φ (∑ i, ℓ i (aux_sym_7139 k (ι (z j))) * (l (h_step_54936 i) : L)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, of_apply, h_step_1149 _ h_step_36618]
    rw [mul_comm _ ((l (h_step_54936 i) : ℚ) : L), show ((l (h_step_54936 i) : ℚ) : L) = ι ((l (h_step_54936 i) : ℚ) : K) by simp [hι], hι,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hsum]
  refine (h_step_28861 _ ?_).2 ?_
  · simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨z j, h_step_36618, Or.inl rfl⟩
  · have := h_step_226 h_step_51346 (z j) h_step_36618
    have h_step_26775 : l (ι (z j)) = 0 := hl.2 _ ((hv1 _).mpr (hzu j))
    simpa [h_step_26775] using this

end aux_sym_5167.AuxNs5216.AuxNs2191
