import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open LieAlgebra LieModule LieAlgebra.IsKilling LieSubalgebra Set

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem complex_lem_98 (b : (rootSystem H).Base) (α : b.support) : (α : Weight ℂ H L).IsNonZero := by
  obtain ⟨⟨α, hα⟩, -⟩ := α
  simpa using hα

theorem aux_eq_zero_lem_1047 (b : (rootSystem H).Base) (e f : b.support → L)
    (aux_sym_10782 : ∀ α : b.support, e α ∈ rootSpace H α) (aux_sym_4011 : ∀ α : b.support, f α ∈ rootSpace H (-↑α))
    (i j : b.support) (hij : i ≠ j) : ⁅e i, f j⁆ = 0 := by
  set χ : H → ℂ := ⇑i.val.val - ⇑j.val.val with hχ
  suffices rootSpace H χ = ⊥ by
    have aux : ⁅e i, f j⁆ ∈ rootSpace H χ := by
      rw [hχ, sub_eq_add_neg]
      exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (aux_sym_10782 i) (aux_sym_4011 j)
    simpa [this] using aux
  replace hij : χ ≠ 0 := by contrapose hij; rw [hχ, sub_eq_zero] at hij; aesop
  have := b.sub_notMem_range_root i.property j.property
  simp only [rootSystem_root_apply, mem_range, Subtype.exists, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_prop, not_exists, not_and, ne_eq] at this
  contrapose! this
  exact ⟨⟨χ, this⟩, hij, LinearMap.ext fun x ↦ by simp [hχ]⟩

theorem aux_eq_lem_4359 (b : (rootSystem H).Base) (e : b.support → L)
    (aux_sym_10782 : ∀ α : b.support, e α ∈ rootSpace H α) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), e i⁆ = b.cartanMatrix i j • e i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (aux_sym_10782 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply]
  rfl

theorem aux_eq_lem_13327 (b : (rootSystem H).Base) (f : b.support → L)
    (aux_sym_4011 : ∀ α : b.support, f α ∈ rootSpace H (-↑α)) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), f i⁆ = -b.cartanMatrix i j • f i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [neg_smul, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (aux_sym_4011 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply, Pi.neg_apply,
    neg_smul]
  rfl

theorem aux_eq_zero_lem_1439 (b : (rootSystem H).Base) (i j : b.support) :
    ⁅(((rootSystem H).coroot i : H) : L), (((rootSystem H).coroot j : H) : L)⁆ = 0 := by
  simp [← LieSubalgebra.coe_bracket, trivial_lie_zero]

theorem lin_indep_complex_lem_11 (b : (rootSystem H).Base) :
    LinearIndependent ℂ (fun i : b.support => (((rootSystem H).coroot i : H) : L)) :=
  b.linearIndepOn_coroot.map_injOn H.incl.toLinearMap (by simp)

theorem ne_zero_of_complex_lem_5 (α β : Weight ℂ H L) (hα : α.IsNonZero) (hβ : β.IsNonZero)
    (aux_sym_8036 : rootSpace H ((α : H → ℂ) + β) ≠ ⊥) {a x : L} (ha : a ∈ rootSpace H α) (ha0 : a ≠ 0)
    (hx : x ∈ rootSpace H β) (hx0 : x ≠ 0) : ⁅a, x⁆ ≠ 0 := by
  obtain ⟨a', ha', b', hb', hab⟩ := exists_mem_rootSpace_lie_ne_zero hα aux_sym_8036
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, t • a = a' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span α hα a ha0 ha])
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, s • x = b' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span β hβ x hx0 hx])
  intro h0; apply hab; rw [smul_lie, lie_smul, h0, smul_zero, smul_zero]

abbrev complexDef_218 (L : Type) [LieRing L] [LieAlgebra ℂ L] : RestrictScalars ℚ ℂ L ≃+ L :=
  RestrictScalars.addEquiv ℚ ℂ L

theorem complex_eq_lem_64 (q : ℚ) (x : RestrictScalars ℚ ℂ L) :
    complexDef_218 L (q • x) = (q : ℂ) • complexDef_218 L x := by
  first
  | (rw [RestrictScalars.addEquiv_map_smul]; simp)
  | rfl
  | simp [RestrictScalars.smul_def]

set_option maxHeartbeats 1000000 in
theorem complex_sum_ne_zero_lem_8 (b : (rootSystem H).Base) :
    ∃ V : LieSubalgebra ℚ (RestrictScalars ℚ ℂ L),
      (∀ x : L, (complexDef_218 L).symm x ∈ V → x ∈ H →
        ∃ c : b.support → ℚ, x = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L)) ∧
      (∀ α : H.root, ∃ x : L, (complexDef_218 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) := by
  have nz := complex_lem_98 b
  choose h e f ef_sl2 aux_sym_10782 aux_sym_4011 using fun α ↦ exists_isSl2Triple_of_weight_isNonZero (nz α)
  have h_step_29807 (i : b.support) : h i = (rootSystem H).coroot i :=
    (ef_sl2 i).h_eq_coroot (nz i) (aux_sym_10782 i) (aux_sym_4011 i)
  simp_rw [h_step_29807] at ef_sl2
  let S : Set (RestrictScalars ℚ ℂ L) :=
    range (fun i => (complexDef_218 L).symm (e i)) ∪ range (fun i => (complexDef_218 L).symm (f i))
  let V := lieSpan ℚ (RestrictScalars ℚ ℂ L) S
  have aux_sym_10544 : ∀ i, (complexDef_218 L).symm (e i) ∈ V := fun i => subset_lieSpan (mem_union_left _ ⟨i, rfl⟩)
  have aux_sym_3082 : ∀ i, (complexDef_218 L).symm (f i) ∈ V := fun i => subset_lieSpan (mem_union_right _ ⟨i, rfl⟩)
  have hV : ∀ i : b.support, (complexDef_218 L).symm (((rootSystem H).coroot i : H) : L) ∈ V := by
    intro i
    have := V.lie_mem (aux_sym_10544 i) (aux_sym_3082 i)
    rw [← (ef_sl2 i).lie_e_f]
    exact this
  let hq : b.support → V := fun i => ⟨_, hV i⟩
  let eq' : b.support → V := fun i => ⟨_, aux_sym_10544 i⟩
  let aux_sym_8277 : b.support → V := fun i => ⟨_, aux_sym_3082 i⟩
  have h_step_26873 : lieSpan ℚ V (range eq' ∪ range aux_sym_8277) = ⊤ := by
    have hpre : range eq' ∪ range aux_sym_8277 = ((↑) : V → RestrictScalars ℚ ℂ L) ⁻¹' S := by
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_preimage, S]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact Or.inl ⟨i, Subtype.ext hi⟩
        · exact Or.inr ⟨i, Subtype.ext hi⟩
    rw [hpre]; exact lieSpan_lieSpan_coe_preimage
  have h_step_21558 : LinearIndependent ℚ (fun i : b.support => (complexDef_218 L).symm (((rootSystem H).coroot i : H) : L)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have h1 := congrArg (complexDef_218 L) hg
    rw [map_sum, map_zero] at h1
    simp only [complex_eq_lem_64, AddEquiv.apply_symm_apply] at h1
    have := Fintype.linearIndependent_iff.mp (lin_indep_complex_lem_11 b) (fun j => (g j : ℂ)) h1 i
    exact_mod_cast this
  have hli : LinearIndependent ℚ hq :=
    LinearIndependent.of_comp V.incl.toLinearMap h_step_21558
  have aux_sym_8119 : ∀ i, IsSl2Triple (hq i) (eq' i) (aux_sym_8277 i) := fun i =>
    { h_ne_zero := fun h0 => (ef_sl2 i).h_ne_zero (by
        have := congrArg (fun x : V => complexDef_218 L (x : RestrictScalars ℚ ℂ L)) h0
        exact this)
      lie_e_f := Subtype.ext (ef_sl2 i).lie_e_f
      lie_h_e_nsmul := Subtype.ext (ef_sl2 i).lie_h_e_nsmul
      lie_h_f_nsmul := Subtype.ext (ef_sl2 i).lie_h_f_nsmul }
  let aux_sym_7169 : LieSubalgebra ℚ V := lieSpan ℚ V (range hq)
  let aux_sym_4879 : LieAlgebra.Basis b.support aux_sym_7169 :=
    { A := b.cartanMatrix
      h := hq
      e := eq'
      f := aux_sym_8277
      cartan_eq_lieSpan := rfl
      span_ef := h_step_26873
      linInd := hli
      nondegen := b.cartanMatrix_nondegenerate
      sl2 := aux_sym_8119
      lie_h_h := fun i j => Subtype.ext (aux_eq_zero_lem_1439 b i j)
      lie_h_e := fun i j => Subtype.ext (aux_eq_lem_4359 b e aux_sym_10782 i j)
      lie_h_f := fun i j => Subtype.ext (aux_eq_lem_13327 b f aux_sym_4011 i j)
      lie_e_f_ne := fun i j hij => Subtype.ext (aux_eq_zero_lem_1047 b e f aux_sym_10782 aux_sym_4011 i j hij) }
  refine ⟨V, ?_, ?_⟩
  · intro x hxV hxH
    have h_step_16007 : ∀ y : V, y ∈ aux_sym_7169 → complexDef_218 L (y : RestrictScalars ℚ ℂ L) ∈ H := by
      intro y hy
      induction hy using lieSpan_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ((rootSystem H).coroot i).2
      | zero => exact H.zero_mem
      | add y z _ _ hy hz => exact H.add_mem hy hz
      | smul q y _ hy =>
        show complexDef_218 L (q • (y : RestrictScalars ℚ ℂ L)) ∈ H
        rw [complex_eq_lem_64]; exact H.smul_mem _ hy
      | lie y z _ _ hy hz => exact H.lie_mem hy hz
    letI := aux_sym_4879.isLieAbelian_cartan
    have h0 : (⟨_, hxV⟩ : V) ∈ rootSpace aux_sym_7169 (0 : aux_sym_7169 → ℚ) := by
      rw [mem_genWeightSpace]
      intro y
      refine ⟨1, ?_⟩
      simp only [pow_one, Pi.zero_apply, zero_smul, sub_zero, LieModule.toEnd_apply_apply]
      apply Subtype.ext
      have hy := h_step_16007 y.1 y.2
      have : ⁅(⟨_, hy⟩ : H), (⟨x, hxH⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have h5 := congrArg Subtype.val this
      exact h5
    have hc1 : aux_sym_7169.toLieSubmodule = rootSpace aux_sym_7169 0 := aux_sym_4879.cartan_eq
    have aux_sym_514 : (aux_sym_7169 : Submodule ℚ V) = Submodule.span ℚ (range hq) := aux_sym_4879.coe_cartan_eq_span
    have h1 : (⟨_, hxV⟩ : V) ∈ aux_sym_7169 := by rw [← hc1] at h0; exact h0
    have h2 : (⟨_, hxV⟩ : V) ∈ Submodule.span ℚ (range hq) := by rw [← aux_sym_514]; exact h1
    have h_step_5243 : ∀ v ∈ Submodule.span ℚ (range hq), ∃ c : b.support → ℚ,
        complexDef_218 L (v : RestrictScalars ℚ ℂ L) = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) := by
      intro v aux_sym_6589
      induction aux_sym_6589 using Submodule.span_induction with
      | mem v aux_sym_6589 =>
        obtain ⟨i, rfl⟩ := aux_sym_6589
        classical
        refine ⟨Pi.single i 1, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, Rat.cast_one, one_smul]; rfl
        · intro j _ hj; simp [Pi.single_apply, hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | zero => exact ⟨0, by show complexDef_218 L 0 = _; simp⟩
      | add v w _ _ aux_sym_6589 hw =>
        obtain ⟨c, hc⟩ := aux_sym_6589
        obtain ⟨d, hd⟩ := hw
        refine ⟨c + d, ?_⟩
        show complexDef_218 L ((v : RestrictScalars ℚ ℂ L) + (w : RestrictScalars ℚ ℂ L)) = _
        rw [map_add, hc, hd, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Rat.cast_add, add_smul]
      | smul q v _ aux_sym_6589 =>
        obtain ⟨c, hc⟩ := aux_sym_6589
        refine ⟨q • c, ?_⟩
        show complexDef_218 L (q • (v : RestrictScalars ℚ ℂ L)) = _
        rw [complex_eq_lem_64, hc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_smul]
    obtain ⟨c, hc⟩ := h_step_5243 _ h2
    exact ⟨c, hc⟩
  · let pp : H.root → Prop := fun α =>
      (∃ x : L, (complexDef_218 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) ∧
        (∃ x : L, (complexDef_218 L).symm x ∈ V ∧ x ∈ rootSpace H (-(α.1 : H → ℂ)) ∧ x ≠ 0)
    have main : ∀ α : H.root, pp α := by
      intro α
      refine b.induction_add (p := pp) α ?_ ?_ ?_
      · intro i hi
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hx1, hx2, hx3⟩, ⟨y, hy1, hy2, h_step_40754⟩⟩ := hi
        have hneg : (((rootSystem H).reflectionPerm i i).1 : H → ℂ) = -((i.1 : Weight ℂ H L) : H → ℂ) := by
          have h1 : (rootSystem H).root ((rootSystem H).reflectionPerm i i) = -(rootSystem H).root i := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          funext u
          exact congrArg (fun φ : Module.Dual ℂ H => φ u) h1
        rw [hneg, neg_neg]
        exact ⟨⟨y, hy1, hy2, h_step_40754⟩, ⟨x, hx1, hx2, hx3⟩⟩
      · intro i hi
        let i' : b.support := ⟨i, hi⟩
        have a1 : e i' ∈ rootSpace H ((i.1 : Weight ℂ H L) : H → ℂ) := aux_sym_10782 i'
        have a2 : f i' ∈ rootSpace H (-((i.1 : Weight ℂ H L) : H → ℂ)) := aux_sym_4011 i'
        exact ⟨⟨e i', aux_sym_10544 i', a1, (ef_sl2 i').e_ne_zero⟩, ⟨f i', aux_sym_3082 i', a2, (ef_sl2 i').f_ne_zero⟩⟩
      · intro i j k hk hi hj
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hxV, hx, hx0⟩, ⟨y, hyV, hy, hy0⟩⟩ := hi
        let j' : b.support := ⟨j, hj⟩
        have h_step_8266 : (i.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root i
        have h_step_5964 : (j.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root j
        have hk' : (k.1 : H → ℂ) = (j.1 : H → ℂ) + (i.1 : H → ℂ) := by
          funext u
          have := DFunLike.congr_fun hk u
          simp only [LinearMap.add_apply] at this
          show (k.1 : H → ℂ) u = (j.1 : H → ℂ) u + (i.1 : H → ℂ) u
          rw [add_comm]; exact this
        have aux_sym_8036 : rootSpace H ((j.1 : H → ℂ) + (i.1 : H → ℂ)) ≠ ⊥ := by
          rw [← hk']; exact k.1.genWeightSpace_ne_bot
        have h_step_18726 := ne_zero_of_complex_lem_5 j.1 i.1 h_step_5964 h_step_8266 aux_sym_8036 (aux_sym_10782 j') (ef_sl2 j').e_ne_zero hx hx0
        have hmem : ⁅e j', x⁆ ∈ rootSpace H (k.1 : H → ℂ) := by
          rw [hk']; exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (aux_sym_10782 j') hx
        have hsum : ((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ) =
            ((-k.1 : Weight ℂ H L) : H → ℂ) := by
          rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg, hk', neg_add]
        have hne' : rootSpace H (((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ)) ≠ ⊥ := by
          rw [hsum]; exact (-k.1).genWeightSpace_ne_bot
        have h_step_19906 := ne_zero_of_complex_lem_5 (-j.1) (-i.1) h_step_5964.neg h_step_8266.neg hne'
          (by rw [Weight.coe_neg]; exact aux_sym_4011 j') (ef_sl2 j').f_ne_zero
          (by rw [Weight.coe_neg]; exact hy) hy0
        have h_step_25680 : ⁅f j', y⁆ ∈ rootSpace H (-(k.1 : H → ℂ)) := by
          have := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (aux_sym_4011 j') hy
          rw [hk', neg_add]; exact this
        exact ⟨⟨_, V.lie_mem (aux_sym_10544 j') hxV, hmem, h_step_18726⟩, ⟨_, V.lie_mem (aux_sym_3082 j') hyV, h_step_25680, h_step_19906⟩⟩
    exact fun α => (main α).1


theorem eq_of_complex_sum_lem (b : (rootSystem H).Base) (u v : L) (t : ℂ)
    (hu : ∃ c : b.support → ℚ, u = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (aux_sym_6589 : ∃ c : b.support → ℚ, v = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (hu0 : u ≠ 0) (htv : v = t • u) : ∃ q : ℚ, t = q := by
  obtain ⟨aux_sym_1945, hcu⟩ := hu
  obtain ⟨aux_sym_3836, h_step_8070⟩ := aux_sym_6589
  have hsum : ∑ i, ((aux_sym_3836 i : ℂ) - t * aux_sym_1945 i) • (((rootSystem H).coroot i : H) : L) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hcu, ← h_step_8070]
    rw [htv, sub_self]
  have aux_sym_8385 := Fintype.linearIndependent_iff.mp (lin_indep_complex_lem_11 b) _ hsum
  obtain ⟨i, hi⟩ : ∃ i, aux_sym_1945 i ≠ 0 := by
    by_contra aux_sym_8036
    simp only [ne_eq, not_exists, not_not] at aux_sym_8036
    apply hu0
    rw [hcu]; simp [aux_sym_8036]
  have hci : (aux_sym_1945 i : ℂ) ≠ 0 := by exact_mod_cast hi
  refine ⟨aux_sym_3836 i / aux_sym_1945 i, ?_⟩
  rw [Rat.cast_div, eq_div_iff hci]
  linear_combination -(aux_sym_8385 i)

end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]

theorem aux_sym_8117 (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ e : ↥(LieSubalgebra.root (H := H)) → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : ↥(LieSubalgebra.root (H := H)), (γ.1 : H → ℂ) = α.1 + β.1 →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : ↥(LieSubalgebra.root (H := H)), (β.1 : H → ℂ) = -(α.1 : H → ℂ) →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L) := by
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  obtain ⟨V, hH, hR⟩ := complex_sum_ne_zero_lem_8 b
  choose e h_step_36868 he heN using hR
  have hnz : ∀ α : H.root, (α.1 : Weight ℂ H L).IsNonZero := fun α => H.isNonZero_coe_root α
  have h_step_44255 : ∀ α : H.root, ((coroot α.1 : H) : L) ≠ 0 := by
    intro α h0
    have : coroot α.1 = 0 := Subtype.ext h0
    exact hnz α (coroot_eq_zero_iff.mp this)
  have h_step_41291 : ∀ (x y : L) (γ : H → ℂ), x ∈ rootSpace H γ → y ∈ rootSpace H (-γ) → ⁅x, y⁆ ∈ H := by
    intro x y γ hx hy
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
    have h2 : ⁅x, y⁆ ∈ rootSpace H (0 : H → ℂ) := by rw [← add_neg_cancel γ]; exact h1
    rw [rootSpace_zero_eq] at h2
    exact h2
  have h_step_10306 : ∀ α : H.root, rootSpace H (0 : H → ℂ) ≠ ⊥ := by
    intro α h0
    have h1 : ((coroot α.1 : H) : L) ∈ rootSpace H (0 : H → ℂ) := by
      rw [rootSpace_zero_eq]; exact (coroot α.1).2
    rw [h0] at h1
    exact h_step_44255 α ((LieSubmodule.mem_bot _).mp h1)
  have hneg : ∀ α : H.root, ∃ δ : H.root, (δ.1 : H → ℂ) = -(α.1 : H → ℂ) := fun α =>
    ⟨⟨-α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnz α).neg⟩⟩, Weight.coe_neg⟩
  refine ⟨e, fun α => ⟨he α, heN α⟩, ?_, ?_⟩
  · intro α β γ hγ
    have hmem : ⁅e α, e β⁆ ∈ rootSpace H (γ.1 : H → ℂ) := by
      rw [hγ]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace (he α) (he β)
    have aux_sym_2720 := toSubmodule_rootSpace_eq_span γ.1 (hnz γ) (e γ) (heN γ) (he γ)
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t • e γ = ⁅e α, e β⁆ :=
      Submodule.mem_span_singleton.mp (by rw [← aux_sym_2720]; exact hmem)
    obtain ⟨δ, hδ⟩ := hneg γ
    have h_step_41054 : e δ ∈ rootSpace H (-(γ.1 : H → ℂ)) := by rw [← hδ]; exact he δ
    have aux_sym_8036 : rootSpace H ((γ.1 : H → ℂ) + (δ.1 : H → ℂ)) ≠ ⊥ := by
      rw [hδ, add_neg_cancel]; exact h_step_10306 γ
    have hu0 : ⁅e γ, e δ⁆ ≠ 0 :=
      ne_zero_of_complex_lem_5 γ.1 δ.1 (hnz γ) (hnz δ) aux_sym_8036 (he γ) (heN γ) (he δ) (heN δ)
    have huH : ⁅e γ, e δ⁆ ∈ H := h_step_41291 _ _ _ (he γ) h_step_41054
    have h_step_738 : ⁅⁅e α, e β⁆, e δ⁆ ∈ H := h_step_41291 _ _ _ hmem h_step_41054
    have huV : (complexDef_218 L).symm ⁅e γ, e δ⁆ ∈ V := V.lie_mem (h_step_36868 γ) (h_step_36868 δ)
    have h_step_699 : (complexDef_218 L).symm ⁅⁅e α, e β⁆, e δ⁆ ∈ V :=
      V.lie_mem (V.lie_mem (h_step_36868 α) (h_step_36868 β)) (h_step_36868 δ)
    obtain ⟨q, hq⟩ := eq_of_complex_sum_lem b _ _ t (hH _ huV huH) (hH _ h_step_699 h_step_738) hu0 (by rw [← ht, smul_lie])
    exact ⟨q, by rw [← ht, hq]⟩
  · intro α β hβ
    have h_step_6429 : e β ∈ rootSpace H (-(α.1 : H → ℂ)) := by rw [← hβ]; exact he β
    have hw : ⁅e α, e β⁆ ∈ H := h_step_41291 _ _ _ (he α) h_step_6429
    have hcs : (⟨_, hw⟩ : H) ∈ corootSpace (α.1 : H → ℂ) :=
      (mem_corootSpace _).mpr (Submodule.subset_span ⟨e α, he α, e β, h_step_6429, rfl⟩)
    have hcs' : (⟨_, hw⟩ : H) ∈ (ℂ ∙ coroot α.1) := by
      rw [← coe_corootSpace_eq_span_singleton]; exact hcs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hcs'
    have ht' : ⁅e α, e β⁆ = t • ((coroot α.1 : H) : L) := by
      have := congrArg Subtype.val ht
      exact this.symm
    have h_step_699 : (complexDef_218 L).symm ⁅e α, e β⁆ ∈ V := V.lie_mem (h_step_36868 α) (h_step_36868 β)
    have h_step_19642 : ∃ c : b.support → ℚ,
        ((coroot α.1 : H) : L) = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) := by
      obtain ⟨c, hc⟩ : ∃ c : b.support → ℤ, ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) =
          ((coroot α.1 : H) : L) := by
        have h1 := b.coroot_mem_span_int α
        rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h1
        obtain ⟨c, hc⟩ := h1
        refine ⟨c, ?_⟩
        rw [← rootSystem_coroot_apply, ← hc]
        simp [Int.cast_smul_eq_zsmul]
      exact ⟨fun i => (c i : ℚ), by rw [← hc]; simp⟩
    obtain ⟨q, hq⟩ := eq_of_complex_sum_lem b _ _ t h_step_19642 (hH _ h_step_699 hw) (h_step_44255 α) ht'
    exact ⟨q, by rw [ht', hq]⟩

end

end aux_sym_6671.aux_sym_7961
