import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.MatrixLinearNs2274CardExistsFinrank
import Proofs.MatrixLinear.MatrixLinearNs2274Submodule170

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module

namespace MatrixLinearNs2274

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem finrank_card_exists_of_submodule_lem (hL : LinearRecurrenceNs64) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (Γ : Finset (Place k F)) (hU : U ≤ X.R 2 0) (hc : 3 * genus k F ≤ finrank k U + c + 3)
    (hg : 100 ≤ genus k F) (hΓ : Γ.card ≤ 4 * genus k F) (hK : ∀ P ∈ Γ, X.K P = 0) :
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W,
      (∀ P ∈ Γ, P.suppSumProdDef 0 w) ∧ ((∀ P ∈ Γ, P.suppSumProdDef 1 w) → w = 0) := by
  classical
  have : Infinite k := by
    have := (inferInstance : MatrixLinearNs232 k F).val_fld_182
    infer_instance
  have hreg : U ≤ submoduleDef_170 hL Γ := fun f hf P hP => matrix_linear_prop_lem_1620 hL X (hK P hP) (hU hf)
  have InfPlacePrimeCardStruct : ∀ (P : Place k F) {a b : F}, P.suppSumProdDef 0 a → P.suppSumProdDef 0 b →
      P.val (a * b) = P.val a * P.val b :=
    fun P _ _ ha hb => P.artin_galois_mem_lem_24 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 ha hb
  obtain ⟨part, core_arithmetic_le_lem_6836⟩ := MvpolyPolyCoeffStruct68 ↥Γ
  let A : Fin 5 → Finset (Place k F) := fun i =>
    (Finset.univ.filter fun x : ↥Γ => part x = i).map (Function.Embedding.subtype _)
  have h_step_hyp_49852 : ∀ i, (A i).card = (Finset.univ.filter fun x : ↥Γ => part x = i).card :=
    fun i => Finset.card_map _
  have h_step_hyp_45014 : ∀ i (x : ↥Γ), x.1 ∈ A i ↔ part x = i := by
    intro i x
    simp [A]
  have h_mem_hyp_890 : ∀ i, ∀ P ∈ A i, P ∈ Γ := by
    intro i P hP
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype] at hP
    obtain ⟨x, -, rfl⟩ := hP
    exact x.2
  have h_step_hyp_11976 : ∀ i, (A i).card ≤ 4 * genus k F / 5 + 1 := by
    intro i
    have := core_arithmetic_le_lem_6836 i
    rw [Fintype.card_coe] at this
    rw [h_step_hyp_49852]
    omega
  have h_disjoint_ne_hyp : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hPi h_step_hyp_54458
    have hP := h_mem_hyp_890 i P hPi
    exact hij (((h_step_hyp_45014 i ⟨P, hP⟩).mp hPi).symm.trans ((h_step_hyp_45014 j ⟨P, hP⟩).mp h_step_hyp_54458))
  have hu : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ U, (∀ P ∈ A j, P.val u = 0) ∧
      ((A i).filter fun P => P.val u = 0).card ≤ c := by
    intro i j hij
    obtain ⟨Y, hY, h_mem_hyp_1758⟩ := matrix_linear_eq_of_finrank_submodule_lem_2 hL X U c hU hc (A j) (A i) (h_disjoint_ne_hyp j i (Ne.symm hij))
      (fun P hP => hK P (by rcases Finset.mem_union.mp hP with h | h <;> exact h_mem_hyp_890 _ P h))
      (by have := h_step_hyp_11976 i; have := h_step_hyp_11976 j; omega)
    obtain ⟨y, hy, hy0⟩ := card_exists_of_finrank_submodule_lem Y c (by rw [Fintype.card_coe]; exact hY)
    obtain ⟨u, h_eq_hyp_4496, hu0, h_step_hyp_306⟩ := h_mem_hyp_1758 y hy
    refine ⟨u, h_eq_hyp_4496, hu0, ?_⟩
    simp_rw [h_step_hyp_306] at hy0
    rwa [card_eq_lem_298 (A i) (fun P => P.val u = 0)] at hy0
  choose! u h_eq_hyp_4496 hu0 hucard using hu
  have h4 : ∀ i : Fin 5, (Finset.univ.erase i).card = 4 := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  let m : Fin 5 → F := fun i => ∏ j ∈ Finset.univ.erase i, u i j
  have h_mem_hyp_1234 : ∀ i, m i ∈ U ^ 4 := by
    intro i
    have key : ∀ s : Finset (Fin 5), s ⊆ Finset.univ.erase i → ∏ j ∈ s, u i j ∈ U ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.prod_empty, Finset.card_empty, pow_zero]
        exact Submodule.one_le.mp le_rfl
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Submodule.mul_mem_mul
          (h_eq_hyp_4496 i a (Finset.ne_of_mem_erase (hs (Finset.mem_insert_self a s))).symm)
          (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
    simpa [h4 i] using key _ (Finset.Subset.refl _)
  have h_mem_hyp_2614 : ∀ i, m i ∈ submoduleDef_170 hL Γ := fun i => matrix_linear_prop_of_submodule_abs_lem hL hreg 4 (h_mem_hyp_1234 i)
  have h_mem_hyp_264 : ∀ i, ∀ P ∈ Γ, P.val (m i) = ∏ j ∈ Finset.univ.erase i, P.val (u i j) :=
    fun i P hP => (prod_mem_lem_162 hL P _ _ fun j hj =>
      hreg (h_eq_hyp_4496 i j (Finset.ne_of_mem_erase hj).symm) P hP).1
  let Z : Fin 5 → Finset (Place k F) := fun i => (A i).filter fun P => P.val (m i) = 0
  have IsConvexMeasureExistsPred82 : ∀ i, (Z i).card ≤ 4 * c := by
    intro i
    have hsub : Z i ⊆ (Finset.univ.erase i).biUnion
        fun j => (A i).filter fun P => P.val (u i j) = 0 := by
      intro P hP
      obtain ⟨h_step_hyp_15192, h0⟩ := Finset.mem_filter.mp hP
      rw [h_mem_hyp_264 i P (h_mem_hyp_890 i P h_step_hyp_15192)] at h0
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨h_step_hyp_15192, hj0⟩⟩
    calc (Z i).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, ((A i).filter fun P => P.val (u i j) = 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.erase i, c :=
        Finset.sum_le_sum fun j hj => hucard i j (Finset.ne_of_mem_erase hj).symm
      _ = 4 * c := by rw [Finset.sum_const, h4 i, smul_eq_mul]
  have hY : ∀ i, ∃ Y : Submodule k (↥(A i \ Z i) → k), (A i \ Z i).card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ v ∈ U, (∀ P ∈ (∅ : Finset (Place k F)), P.val v = 0) ∧
        ∀ P : ↥(A i \ Z i), y P = P.1.val v := fun i =>
    matrix_linear_eq_of_finrank_submodule_lem_2 hL X U c hU hc ∅ (A i \ Z i) (Finset.disjoint_empty_left _)
      (fun P hP => by
        rw [Finset.empty_union] at hP
        exact hK P (h_mem_hyp_890 i P (Finset.mem_sdiff.mp hP).1))
      (by
        have := h_step_hyp_11976 i
        have := Finset.card_le_card (Finset.sdiff_subset (s := A i) (t := Z i))
        simp only [Finset.card_empty]
        omega)
  choose Y h_exists_hyp_348 h_mem_hyp_1758 using hY
  have h5 : U ^ 5 ≤ submoduleDef_170 hL Γ := matrix_linear_prop_of_submodule_abs_lem hL hreg 5
  let φ := combinatoricsGraphDef_354 hL (U ^ 5) h5
  have hmul : ∀ i, ∀ v ∈ U, v * m i ∈ U ^ 5 := fun i v core_arithmetic_eq_lem_15176 => by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ']
    exact Submodule.mul_mem_mul core_arithmetic_eq_lem_15176 (h_mem_hyp_1234 i)
  let T : Fin 5 → Submodule k (↥Γ → k) := fun i =>
    Submodule.span k {f | ∃ v ∈ U, f = fun x : ↥Γ => x.1.val (v * m i)}
  have h_step_hyp_5246 : ∀ i, T i ≤ LinearMap.range φ := by
    intro i
    rw [Submodule.span_le]
    rintro f ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    exact ⟨⟨v * m i, hmul i v core_arithmetic_eq_lem_15176⟩, rfl⟩
  have hT : ∀ i, ∀ f ∈ T i, ∀ x : ↥Γ, part x ≠ i → f x = 0 := by
    intro i f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hf
      intro x hx
      have hxA : x.1 ∈ A (part x) := (h_step_hyp_45014 _ x).mpr rfl
      change x.1.val (v * m i) = 0
      rw [InfPlacePrimeCardStruct x.1 (hreg core_arithmetic_eq_lem_15176 x.1 x.2) (h_mem_hyp_2614 i x.1 x.2), h_mem_hyp_264 i x.1 x.2,
        Finset.prod_eq_zero (i := part x) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
          (hu0 i (part x) (Ne.symm hx) x.1 hxA), mul_zero]
    | zero => intro x _; rfl
    | add f g _ _ hf hg => intro x hx; simp [hf x hx, hg x hx]
    | smul a f _ hf => intro x hx; simp [hf x hx]
  have hcard : ∀ i, (Finset.univ.filter fun x : ↥Γ => part x = i).card ≤
      finrank k (T i) + 5 * c := by
    intro i
    rw [← h_step_hyp_49852]
    have h_step_hyp_36144 : ∀ x : ↥(A i \ Z i), x.1 ∈ Γ := fun x => h_mem_hyp_890 i x.1 (Finset.mem_sdiff.mp x.2).1
    let ψ : (↥Γ → k) →ₗ[k] (↥(A i \ Z i) → k) :=
      LinearMap.pi fun x => (x.1.val (m i))⁻¹ • LinearMap.proj ⟨x.1, h_step_hyp_36144 x⟩
    have h_eq_hyp_4784 : Y i ≤ (T i).map ψ := by
      intro y hy
      obtain ⟨v, core_arithmetic_eq_lem_15176, -, hyv⟩ := h_mem_hyp_1758 i y hy
      refine ⟨fun x : ↥Γ => x.1.val (v * m i), Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, ?_⟩
      funext x
      have hm0 : x.1.val (m i) ≠ 0 := fun h =>
        (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, h⟩)
      simp only [ψ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [hyv x, InfPlacePrimeCardStruct x.1 (hreg core_arithmetic_eq_lem_15176 x.1 (h_step_hyp_36144 x)) (h_mem_hyp_2614 i x.1 (h_step_hyp_36144 x))]
      field_simp
    have e1 : finrank k (Y i) ≤ finrank k ((T i).map ψ) := Submodule.finrank_mono h_eq_hyp_4784
    have e2 := Submodule.finrank_map_le ψ (T i)
    have matrix_linear_eq_lem_9940 := h_exists_hyp_348 i
    have matrix_linear_eq_lem_662 : (A i \ Z i).card + (Z i).card = (A i).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have matrix_linear_eq_lem_8308 := IsConvexMeasureExistsPred82 i
    omega
  have hQ := finrank_card_le_of_submodule_lem_6 part (LinearMap.range φ) T c h_step_hyp_5246 hT hcard
  rw [Fintype.card_coe] at hQ
  obtain ⟨W₀, h_step_hyp_49882⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hinj : Function.Injective (φ.domRestrict W₀) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v core_arithmetic_eq_lem_15176 => ?_)
    have hmem : (v : ↥(U ^ 5)) ∈ LinearMap.ker φ ⊓ W₀ := ⟨core_arithmetic_eq_lem_15176, v.2⟩
    rw [h_step_hyp_49882.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hrange : LinearMap.range (φ.domRestrict W₀) = LinearMap.range φ := by
    rw [LinearMap.range_domRestrict]
    refine le_antisymm (LinearMap.map_le_range) ?_
    rintro y ⟨v, rfl⟩
    have core_arithmetic_eq_lem_15176 : v ∈ LinearMap.ker φ ⊔ W₀ := by rw [h_step_hyp_49882.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp core_arithmetic_eq_lem_15176
    exact ⟨b, hb, by rw [map_add, LinearMap.mem_ker.mp ha, zero_add]⟩
  let e := LinearEquiv.ofInjective _ hinj
  have : Module.Finite k W₀ := Module.Finite.equiv e.symm
  refine ⟨W₀.map (U ^ 5).subtype, Submodule.map_subtype_le _ _, inferInstance, ?_, ?_⟩
  · have e1 := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) W₀).finrank_eq
    have e2 := e.finrank_eq
    rw [hrange] at e2
    omega
  · rintro w ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    refine ⟨fun P hP => h5 v.2 P hP, fun h1 => ?_⟩
    have hφ : φ v = 0 := by
      funext x
      change x.1.val v.1 = 0
      apply x.1.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816
      rw [map_zero, sub_zero]
      exact h1 x.1 x.2
    have hmem : v ∈ LinearMap.ker φ ⊓ W₀ := ⟨hφ, core_arithmetic_eq_lem_15176⟩
    rw [h_step_hyp_49882.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]

end MatrixLinearNs2274

theorem matrix_linear_eq_lem_9874 : IsArtinGaloisEqPred564 := fun hL _ _ _ _ _ _ X U c Γ => MatrixLinearNs2274.finrank_card_exists_of_submodule_lem hL X U c Γ

end Arithmetic2.CoreArithmeticNs3662.Pair
