import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.FinrankSubmoduleLinearMapEqZero3
import Proofs.Submodule.FinrankSubmoduleLinearMap7

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module

namespace AuxNs5489

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem finrank_card_eq_zero_of_submodule_lem (hL : AuxNs2638) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (Γ : Finset (aux_sym_9762 k F)) (hU : U ≤ X.R 2 0) (hc : 3 * aux_sym_2928 k F ≤ finrank k U + c + 3)
    (hg : 100 ≤ aux_sym_2928 k F) (hΓ : Γ.card ≤ 4 * aux_sym_2928 k F) (hK : ∀ P ∈ Γ, X.K P = 0) :
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W,
      (∀ P ∈ Γ, P.aux_decl_218 0 w) ∧ ((∀ P ∈ Γ, P.aux_decl_218 1 w) → w = 0) := by
  classical
  have : Infinite k := by
    have := (inferInstance : AuxNs699 k F).fld_78
    infer_instance
  have hreg : U ≤ submoduleFinsetDef_9 hL Γ := fun f hf P hP => aux_lem_21943 hL X (hK P hP) (hU hf)
  have aux_sym_5794 : ∀ (P : aux_sym_9762 k F) {a b : F}, P.aux_decl_218 0 a → P.aux_decl_218 0 b →
      P.val (a * b) = P.val a * P.val b :=
    fun P _ _ ha hb => P.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 ha hb
  obtain ⟨part, aux_sym_11019⟩ := aux_lem_32523 ↥Γ
  let A : Fin 5 → Finset (aux_sym_9762 k F) := fun i =>
    (Finset.univ.filter fun x : ↥Γ => part x = i).map (Function.Embedding.subtype _)
  have h_step_44123 : ∀ i, (A i).card = (Finset.univ.filter fun x : ↥Γ => part x = i).card :=
    fun i => Finset.card_map _
  have h_step_39747 : ∀ i (x : ↥Γ), x.1 ∈ A i ↔ part x = i := by
    intro i x
    simp [A]
  have h_step_11015 : ∀ i, ∀ P ∈ A i, P ∈ Γ := by
    intro i P hP
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype] at hP
    obtain ⟨x, -, rfl⟩ := hP
    exact x.2
  have h_step_10550 : ∀ i, (A i).card ≤ 4 * aux_sym_2928 k F / 5 + 1 := by
    intro i
    have := aux_sym_11019 i
    rw [Fintype.card_coe] at this
    rw [h_step_44123]
    omega
  have h_step_27803 : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hPi h_step_48230
    have hP := h_step_11015 i P hPi
    exact hij (((h_step_39747 i ⟨P, hP⟩).mp hPi).symm.trans ((h_step_39747 j ⟨P, hP⟩).mp h_step_48230))
  have hu : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ U, (∀ P ∈ A j, P.val u = 0) ∧
      ((A i).filter fun P => P.val u = 0).card ≤ c := by
    intro i j hij
    obtain ⟨Y, hY, h_step_21911⟩ := finrank_submodule_eq_zero_of_finset_lem hL X U c hU hc (A j) (A i) (h_step_27803 j i (Ne.symm hij))
      (fun P hP => hK P (by rcases Finset.mem_union.mp hP with h | h <;> exact h_step_11015 _ P h))
      (by have := h_step_10550 i; have := h_step_10550 j; omega)
    obtain ⟨y, hy, hy0⟩ := finset_card_eq_zero_of_finrank_lem Y c (by rw [Fintype.card_coe]; exact hY)
    obtain ⟨u, h_step_25903, hu0, h_step_241⟩ := h_step_21911 y hy
    refine ⟨u, h_step_25903, hu0, ?_⟩
    simp_rw [h_step_241] at hy0
    rwa [finset_card_eq_lem_22 (A i) (fun P => P.val u = 0)] at hy0
  choose! u h_step_25903 hu0 hucard using hu
  have h4 : ∀ i : Fin 5, (Finset.univ.erase i).card = 4 := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  let m : Fin 5 → F := fun i => ∏ j ∈ Finset.univ.erase i, u i j
  have h_step_15135 : ∀ i, m i ∈ U ^ 4 := by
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
          (h_step_25903 i a (Finset.ne_of_mem_erase (hs (Finset.mem_insert_self a s))).symm)
          (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
    simpa [h4 i] using key _ (Finset.Subset.refl _)
  have h_step_33699 : ∀ i, m i ∈ submoduleFinsetDef_9 hL Γ := fun i => submodule_le_of_finset_lem hL hreg 4 (h_step_15135 i)
  have h_step_2866 : ∀ i, ∀ P ∈ Γ, P.val (m i) = ∏ j ∈ Finset.univ.erase i, P.val (u i j) :=
    fun i P hP => (aux_lem_14696 hL P _ _ fun j hj =>
      hreg (h_step_25903 i j (Finset.ne_of_mem_erase hj).symm) P hP).1
  let Z : Fin 5 → Finset (aux_sym_9762 k F) := fun i => (A i).filter fun P => P.val (m i) = 0
  have aux_sym_5944 : ∀ i, (Z i).card ≤ 4 * c := by
    intro i
    have hsub : Z i ⊆ (Finset.univ.erase i).biUnion
        fun j => (A i).filter fun P => P.val (u i j) = 0 := by
      intro P hP
      obtain ⟨h_step_13420, h0⟩ := Finset.mem_filter.mp hP
      rw [h_step_2866 i P (h_step_11015 i P h_step_13420)] at h0
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨h_step_13420, hj0⟩⟩
    calc (Z i).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, ((A i).filter fun P => P.val (u i j) = 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.erase i, c :=
        Finset.sum_le_sum fun j hj => hucard i j (Finset.ne_of_mem_erase hj).symm
      _ = 4 * c := by rw [Finset.sum_const, h4 i, smul_eq_mul]
  have hY : ∀ i, ∃ Y : Submodule k (↥(A i \ Z i) → k), (A i \ Z i).card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ v ∈ U, (∀ P ∈ (∅ : Finset (aux_sym_9762 k F)), P.val v = 0) ∧
        ∀ P : ↥(A i \ Z i), y P = P.1.val v := fun i =>
    finrank_submodule_eq_zero_of_finset_lem hL X U c hU hc ∅ (A i \ Z i) (Finset.disjoint_empty_left _)
      (fun P hP => by
        rw [Finset.empty_union] at hP
        exact hK P (h_step_11015 i P (Finset.mem_sdiff.mp hP).1))
      (by
        have := h_step_10550 i
        have := Finset.card_le_card (Finset.sdiff_subset (s := A i) (t := Z i))
        simp only [Finset.card_empty]
        omega)
  choose Y h_step_43800 h_step_21911 using hY
  have h5 : U ^ 5 ≤ submoduleFinsetDef_9 hL Γ := submodule_le_of_finset_lem hL hreg 5
  let φ := linearMapDef_64 hL (U ^ 5) h5
  have hmul : ∀ i, ∀ v ∈ U, v * m i ∈ U ^ 5 := fun i v aux_sym_6589 => by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ']
    exact Submodule.mul_mem_mul aux_sym_6589 (h_step_15135 i)
  let T : Fin 5 → Submodule k (↥Γ → k) := fun i =>
    Submodule.span k {f | ∃ v ∈ U, f = fun x : ↥Γ => x.1.val (v * m i)}
  have h_step_4604 : ∀ i, T i ≤ LinearMap.range φ := by
    intro i
    rw [Submodule.span_le]
    rintro f ⟨v, aux_sym_6589, rfl⟩
    exact ⟨⟨v * m i, hmul i v aux_sym_6589⟩, rfl⟩
  have hT : ∀ i, ∀ f ∈ T i, ∀ x : ↥Γ, part x ≠ i → f x = 0 := by
    intro i f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, aux_sym_6589, rfl⟩ := hf
      intro x hx
      have hxA : x.1 ∈ A (part x) := (h_step_39747 _ x).mpr rfl
      change x.1.val (v * m i) = 0
      rw [aux_sym_5794 x.1 (hreg aux_sym_6589 x.1 x.2) (h_step_33699 i x.1 x.2), h_step_2866 i x.1 x.2,
        Finset.prod_eq_zero (i := part x) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
          (hu0 i (part x) (Ne.symm hx) x.1 hxA), mul_zero]
    | zero => intro x _; rfl
    | add f g _ _ hf hg => intro x hx; simp [hf x hx, hg x hx]
    | smul a f _ hf => intro x hx; simp [hf x hx]
  have hcard : ∀ i, (Finset.univ.filter fun x : ↥Γ => part x = i).card ≤
      finrank k (T i) + 5 * c := by
    intro i
    rw [← h_step_44123]
    have h_step_31877 : ∀ x : ↥(A i \ Z i), x.1 ∈ Γ := fun x => h_step_11015 i x.1 (Finset.mem_sdiff.mp x.2).1
    let ψ : (↥Γ → k) →ₗ[k] (↥(A i \ Z i) → k) :=
      LinearMap.pi fun x => (x.1.val (m i))⁻¹ • LinearMap.proj ⟨x.1, h_step_31877 x⟩
    have h_step_27748 : Y i ≤ (T i).map ψ := by
      intro y hy
      obtain ⟨v, aux_sym_6589, -, hyv⟩ := h_step_21911 i y hy
      refine ⟨fun x : ↥Γ => x.1.val (v * m i), Submodule.subset_span ⟨v, aux_sym_6589, rfl⟩, ?_⟩
      funext x
      have hm0 : x.1.val (m i) ≠ 0 := fun h =>
        (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, h⟩)
      simp only [ψ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [hyv x, aux_sym_5794 x.1 (hreg aux_sym_6589 x.1 (h_step_31877 x)) (h_step_33699 i x.1 (h_step_31877 x))]
      field_simp
    have e1 : finrank k (Y i) ≤ finrank k ((T i).map ψ) := Submodule.finrank_mono h_step_27748
    have e2 := Submodule.finrank_map_le ψ (T i)
    have aux_sym_7858 := h_step_43800 i
    have aux_sym_755 : (A i \ Z i).card + (Z i).card = (A i).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have aux_sym_6595 := aux_sym_5944 i
    omega
  have hQ := finrank_card_le_of_submodule_lem_4 part (LinearMap.range φ) T c h_step_4604 hT hcard
  rw [Fintype.card_coe] at hQ
  obtain ⟨W₀, h_step_44149⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hinj : Function.Injective (φ.domRestrict W₀) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v aux_sym_6589 => ?_)
    have hmem : (v : ↥(U ^ 5)) ∈ LinearMap.ker φ ⊓ W₀ := ⟨aux_sym_6589, v.2⟩
    rw [h_step_44149.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hrange : LinearMap.range (φ.domRestrict W₀) = LinearMap.range φ := by
    rw [LinearMap.range_domRestrict]
    refine le_antisymm (LinearMap.map_le_range) ?_
    rintro y ⟨v, rfl⟩
    have aux_sym_6589 : v ∈ LinearMap.ker φ ⊔ W₀ := by rw [h_step_44149.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp aux_sym_6589
    exact ⟨b, hb, by rw [map_add, LinearMap.mem_ker.mp ha, zero_add]⟩
  let e := LinearEquiv.ofInjective _ hinj
  have : Module.Finite k W₀ := Module.Finite.equiv e.symm
  refine ⟨W₀.map (U ^ 5).subtype, Submodule.map_subtype_le _ _, inferInstance, ?_, ?_⟩
  · have e1 := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) W₀).finrank_eq
    have e2 := e.finrank_eq
    rw [hrange] at e2
    omega
  · rintro w ⟨v, aux_sym_6589, rfl⟩
    refine ⟨fun P hP => h5 v.2 P hP, fun h1 => ?_⟩
    have hφ : φ v = 0 := by
      funext x
      change x.1.val v.1 = 0
      apply x.1.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926
      rw [map_zero, sub_zero]
      exact h1 x.1 x.2
    have hmem : v ∈ LinearMap.ker φ ⊓ W₀ := ⟨hφ, aux_sym_6589⟩
    rw [h_step_44149.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]

end AuxNs5489

theorem aux_lem_23414 : auxDef_3450 := fun hL _ _ _ _ _ _ X U c Γ => AuxNs5489.finrank_card_eq_zero_of_submodule_lem hL X U c Γ

end aux_sym_5167.AuxNs6291.Pair
