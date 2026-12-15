import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open LieAlgebra LieModule LieAlgebra.IsKilling LieSubalgebra Set

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem matrix_linear_eq_of_supp_lem_10 (b : (rootSystem H).Base) (α : b.support) : (α : Weight ℂ H L).IsNonZero := by
  obtain ⟨⟨α, hα⟩, -⟩ := α
  simpa using hα

theorem matrix_linear_eq_zero_of_supp_lem_2 (b : (rootSystem H).Base) (e f : b.support → L)
    (poly_mem_lem_46 : ∀ α : b.support, e α ∈ rootSpace H α) (artin_galois_mem_lem_482 : ∀ α : b.support, f α ∈ rootSpace H (-↑α))
    (i j : b.support) (hij : i ≠ j) : ⁅e i, f j⁆ = 0 := by
  set χ : H → ℂ := ⇑i.val.val - ⇑j.val.val with hχ
  suffices rootSpace H χ = ⊥ by
    have aux : ⁅e i, f j⁆ ∈ rootSpace H χ := by
      rw [hχ, sub_eq_add_neg]
      exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (poly_mem_lem_46 i) (artin_galois_mem_lem_482 j)
    simpa [this] using aux
  replace hij : χ ≠ 0 := by contrapose hij; rw [hχ, sub_eq_zero] at hij; aesop
  have := b.sub_notMem_range_root i.property j.property
  simp only [rootSystem_root_apply, mem_range, Subtype.exists, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_prop, not_exists, not_and, ne_eq] at this
  contrapose! this
  exact ⟨⟨χ, this⟩, hij, LinearMap.ext fun x ↦ by simp [hχ]⟩

theorem matrix_eq_of_supp_lem (b : (rootSystem H).Base) (e : b.support → L)
    (poly_mem_lem_46 : ∀ α : b.support, e α ∈ rootSpace H α) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), e i⁆ = b.cartanMatrix i j • e i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (poly_mem_lem_46 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply]
  rfl

theorem matrix_eq_of_supp_lem_2 (b : (rootSystem H).Base) (f : b.support → L)
    (artin_galois_mem_lem_482 : ∀ α : b.support, f α ∈ rootSpace H (-↑α)) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), f i⁆ = -b.cartanMatrix i j • f i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [neg_smul, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (artin_galois_mem_lem_482 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply, Pi.neg_apply,
    neg_smul]
  rfl

theorem matrix_linear_eq_zero_of_supp_lem_8 (b : (rootSystem H).Base) (i j : b.support) :
    ⁅(((rootSystem H).coroot i : H) : L), (((rootSystem H).coroot j : H) : L)⁆ = 0 := by
  simp [← LieSubalgebra.coe_bracket, trivial_lie_zero]

theorem lin_indep_supp_eq_lem (b : (rootSystem H).Base) :
    LinearIndependent ℂ (fun i : b.support => (((rootSystem H).coroot i : H) : L)) :=
  b.linearIndepOn_coroot.map_injOn H.incl.toLinearMap (by simp)

theorem matrix_linear_ne_zero_lem_120 (α β : Weight ℂ H L) (hα : α.IsNonZero) (hβ : β.IsNonZero)
    (coeff_ne_zero_of_val_lem : rootSpace H ((α : H → ℂ) + β) ≠ ⊥) {a x : L} (ha : a ∈ rootSpace H α) (ha0 : a ≠ 0)
    (hx : x ∈ rootSpace H β) (hx0 : x ≠ 0) : ⁅a, x⁆ ≠ 0 := by
  obtain ⟨a', ha', b', hb', hab⟩ := exists_mem_rootSpace_lie_ne_zero hα coeff_ne_zero_of_val_lem
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, t • a = a' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span α hα a ha0 ha])
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, s • x = b' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span β hβ x hx0 hx])
  intro h0; apply hab; rw [smul_lie, lie_smul, h0, smul_zero, smul_zero]

abbrev matrixLinearDef_560 (L : Type) [LieRing L] [LieAlgebra ℂ L] : RestrictScalars ℚ ℂ L ≃+ L :=
  RestrictScalars.addEquiv ℚ ℂ L

theorem matrix_linear_eq_lem_1050 (q : ℚ) (x : RestrictScalars ℚ ℂ L) :
    matrixLinearDef_560 L (q • x) = (q : ℂ) • matrixLinearDef_560 L x := by
  first
  | (rw [RestrictScalars.addEquiv_map_smul]; simp)
  | rfl
  | simp [RestrictScalars.smul_def]

set_option maxHeartbeats 1000000 in
theorem supp_sum_exists_lem_4 (b : (rootSystem H).Base) :
    ∃ V : LieSubalgebra ℚ (RestrictScalars ℚ ℂ L),
      (∀ x : L, (matrixLinearDef_560 L).symm x ∈ V → x ∈ H →
        ∃ c : b.support → ℚ, x = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L)) ∧
      (∀ α : H.root, ∃ x : L, (matrixLinearDef_560 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) := by
  have nz := matrix_linear_eq_of_supp_lem_10 b
  choose h e f ef_sl2 poly_mem_lem_46 artin_galois_mem_lem_482 using fun α ↦ exists_isSl2Triple_of_weight_isNonZero (nz α)
  have h_supp_eq_hyp_28 (i : b.support) : h i = (rootSystem H).coroot i :=
    (ef_sl2 i).h_eq_coroot (nz i) (poly_mem_lem_46 i) (artin_galois_mem_lem_482 i)
  simp_rw [h_supp_eq_hyp_28] at ef_sl2
  let S : Set (RestrictScalars ℚ ℂ L) :=
    range (fun i => (matrixLinearDef_560 L).symm (e i)) ∪ range (fun i => (matrixLinearDef_560 L).symm (f i))
  let V := lieSpan ℚ (RestrictScalars ℚ ℂ L) S
  have coreArithmeticDef_2818 : ∀ i, (matrixLinearDef_560 L).symm (e i) ∈ V := fun i => subset_lieSpan (mem_union_left _ ⟨i, rfl⟩)
  have polynomial_rings_eq_lem_1896 : ∀ i, (matrixLinearDef_560 L).symm (f i) ∈ V := fun i => subset_lieSpan (mem_union_right _ ⟨i, rfl⟩)
  have hV : ∀ i : b.support, (matrixLinearDef_560 L).symm (((rootSystem H).coroot i : H) : L) ∈ V := by
    intro i
    have := V.lie_mem (coreArithmeticDef_2818 i) (polynomial_rings_eq_lem_1896 i)
    rw [← (ef_sl2 i).lie_e_f]
    exact this
  let hq : b.support → V := fun i => ⟨_, hV i⟩
  let eq' : b.support → V := fun i => ⟨_, coreArithmeticDef_2818 i⟩
  let matrixMatrixDef_222 : b.support → V := fun i => ⟨_, polynomial_rings_eq_lem_1896 i⟩
  have h_mem_hyp_2074 : lieSpan ℚ V (range eq' ∪ range matrixMatrixDef_222) = ⊤ := by
    have hpre : range eq' ∪ range matrixMatrixDef_222 = ((↑) : V → RestrictScalars ℚ ℂ L) ⁻¹' S := by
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
  have h_lin_indep_hyp_58 : LinearIndependent ℚ (fun i : b.support => (matrixLinearDef_560 L).symm (((rootSystem H).coroot i : H) : L)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have h1 := congrArg (matrixLinearDef_560 L) hg
    rw [map_sum, map_zero] at h1
    simp only [matrix_linear_eq_lem_1050, AddEquiv.apply_symm_apply] at h1
    have := Fintype.linearIndependent_iff.mp (lin_indep_supp_eq_lem b) (fun j => (g j : ℂ)) h1 i
    exact_mod_cast this
  have hli : LinearIndependent ℚ hq :=
    LinearIndependent.of_comp V.incl.toLinearMap h_lin_indep_hyp_58
  have polynomial_rings_eq_lem_5442 : ∀ i, IsSl2Triple (hq i) (eq' i) (matrixMatrixDef_222 i) := fun i =>
    { h_ne_zero := fun h0 => (ef_sl2 i).h_ne_zero (by
        have := congrArg (fun x : V => matrixLinearDef_560 L (x : RestrictScalars ℚ ℂ L)) h0
        exact this)
      lie_e_f := Subtype.ext (ef_sl2 i).lie_e_f
      lie_h_e_nsmul := Subtype.ext (ef_sl2 i).lie_h_e_nsmul
      lie_h_f_nsmul := Subtype.ext (ef_sl2 i).lie_h_f_nsmul }
  let ArtinGaloisNs2100 : LieSubalgebra ℚ V := lieSpan ℚ V (range hq)
  let MatrixLinearNs1248 : LieAlgebra.Basis b.support ArtinGaloisNs2100 :=
    { A := b.cartanMatrix
      h := hq
      e := eq'
      f := matrixMatrixDef_222
      cartan_eq_lieSpan := rfl
      span_ef := h_mem_hyp_2074
      linInd := hli
      nondegen := b.cartanMatrix_nondegenerate
      sl2 := polynomial_rings_eq_lem_5442
      lie_h_h := fun i j => Subtype.ext (matrix_linear_eq_zero_of_supp_lem_8 b i j)
      lie_h_e := fun i j => Subtype.ext (matrix_eq_of_supp_lem b e poly_mem_lem_46 i j)
      lie_h_f := fun i j => Subtype.ext (matrix_eq_of_supp_lem_2 b f artin_galois_mem_lem_482 i j)
      lie_e_f_ne := fun i j hij => Subtype.ext (matrix_linear_eq_zero_of_supp_lem_2 b e f poly_mem_lem_46 artin_galois_mem_lem_482 i j hij) }
  refine ⟨V, ?_, ?_⟩
  · intro x hxV hxH
    have h_le_hyp_4384 : ∀ y : V, y ∈ ArtinGaloisNs2100 → matrixLinearDef_560 L (y : RestrictScalars ℚ ℂ L) ∈ H := by
      intro y hy
      induction hy using lieSpan_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ((rootSystem H).coroot i).2
      | zero => exact H.zero_mem
      | add y z _ _ hy hz => exact H.add_mem hy hz
      | smul q y _ hy =>
        show matrixLinearDef_560 L (q • (y : RestrictScalars ℚ ℂ L)) ∈ H
        rw [matrix_linear_eq_lem_1050]; exact H.smul_mem _ hy
      | lie y z _ _ hy hz => exact H.lie_mem hy hz
    letI := MatrixLinearNs1248.isLieAbelian_cartan
    have h0 : (⟨_, hxV⟩ : V) ∈ rootSpace ArtinGaloisNs2100 (0 : ArtinGaloisNs2100 → ℚ) := by
      rw [mem_genWeightSpace]
      intro y
      refine ⟨1, ?_⟩
      simp only [pow_one, Pi.zero_apply, zero_smul, sub_zero, LieModule.toEnd_apply_apply]
      apply Subtype.ext
      have hy := h_le_hyp_4384 y.1 y.2
      have : ⁅(⟨_, hy⟩ : H), (⟨x, hxH⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have h5 := congrArg Subtype.val this
      exact h5
    have hc1 : ArtinGaloisNs2100.toLieSubmodule = rootSpace ArtinGaloisNs2100 0 := MatrixLinearNs1248.cartan_eq
    have norm_le_lem_26 : (ArtinGaloisNs2100 : Submodule ℚ V) = Submodule.span ℚ (range hq) := MatrixLinearNs1248.coe_cartan_eq_span
    have h1 : (⟨_, hxV⟩ : V) ∈ ArtinGaloisNs2100 := by rw [← hc1] at h0; exact h0
    have h2 : (⟨_, hxV⟩ : V) ∈ Submodule.span ℚ (range hq) := by rw [← norm_le_lem_26]; exact h1
    have h_submodule_hyp_10 : ∀ v ∈ Submodule.span ℚ (range hq), ∃ c : b.support → ℚ,
        matrixLinearDef_560 L (v : RestrictScalars ℚ ℂ L) = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) := by
      intro v core_arithmetic_eq_lem_15176
      induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
      | mem v core_arithmetic_eq_lem_15176 =>
        obtain ⟨i, rfl⟩ := core_arithmetic_eq_lem_15176
        classical
        refine ⟨Pi.single i 1, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, Rat.cast_one, one_smul]; rfl
        · intro j _ hj; simp [Pi.single_apply, hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | zero => exact ⟨0, by show matrixLinearDef_560 L 0 = _; simp⟩
      | add v w _ _ core_arithmetic_eq_lem_15176 hw =>
        obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176
        obtain ⟨d, hd⟩ := hw
        refine ⟨c + d, ?_⟩
        show matrixLinearDef_560 L ((v : RestrictScalars ℚ ℂ L) + (w : RestrictScalars ℚ ℂ L)) = _
        rw [map_add, hc, hd, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Rat.cast_add, add_smul]
      | smul q v _ core_arithmetic_eq_lem_15176 =>
        obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176
        refine ⟨q • c, ?_⟩
        show matrixLinearDef_560 L (q • (v : RestrictScalars ℚ ℂ L)) = _
        rw [matrix_linear_eq_lem_1050, hc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_smul]
    obtain ⟨c, hc⟩ := h_submodule_hyp_10 _ h2
    exact ⟨c, hc⟩
  · let pp : H.root → Prop := fun α =>
      (∃ x : L, (matrixLinearDef_560 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) ∧
        (∃ x : L, (matrixLinearDef_560 L).symm x ∈ V ∧ x ∈ rootSpace H (-(α.1 : H → ℂ)) ∧ x ≠ 0)
    have main : ∀ α : H.root, pp α := by
      intro α
      refine b.induction_add (p := pp) α ?_ ?_ ?_
      · intro i hi
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hx1, hx2, hx3⟩, ⟨y, hy1, hy2, h_eq_hyp_7082⟩⟩ := hi
        have hneg : (((rootSystem H).reflectionPerm i i).1 : H → ℂ) = -((i.1 : Weight ℂ H L) : H → ℂ) := by
          have h1 : (rootSystem H).root ((rootSystem H).reflectionPerm i i) = -(rootSystem H).root i := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          funext u
          exact congrArg (fun φ : Module.Dual ℂ H => φ u) h1
        rw [hneg, neg_neg]
        exact ⟨⟨y, hy1, hy2, h_eq_hyp_7082⟩, ⟨x, hx1, hx2, hx3⟩⟩
      · intro i hi
        let i' : b.support := ⟨i, hi⟩
        have a1 : e i' ∈ rootSpace H ((i.1 : Weight ℂ H L) : H → ℂ) := poly_mem_lem_46 i'
        have a2 : f i' ∈ rootSpace H (-((i.1 : Weight ℂ H L) : H → ℂ)) := artin_galois_mem_lem_482 i'
        exact ⟨⟨e i', coreArithmeticDef_2818 i', a1, (ef_sl2 i').e_ne_zero⟩, ⟨f i', polynomial_rings_eq_lem_1896 i', a2, (ef_sl2 i').f_ne_zero⟩⟩
      · intro i j k hk hi hj
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hxV, hx, hx0⟩, ⟨y, hyV, hy, hy0⟩⟩ := hi
        let j' : b.support := ⟨j, hj⟩
        have h_eq_hyp_1422 : (i.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root i
        have h_eq_hyp_1018 : (j.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root j
        have hk' : (k.1 : H → ℂ) = (j.1 : H → ℂ) + (i.1 : H → ℂ) := by
          funext u
          have := DFunLike.congr_fun hk u
          simp only [LinearMap.add_apply] at this
          show (k.1 : H → ℂ) u = (j.1 : H → ℂ) u + (i.1 : H → ℂ) u
          rw [add_comm]; exact this
        have coeff_ne_zero_of_val_lem : rootSpace H ((j.1 : H → ℂ) + (i.1 : H → ℂ)) ≠ ⊥ := by
          rw [← hk']; exact k.1.genWeightSpace_ne_bot
        have h_step_hyp_21172 := matrix_linear_ne_zero_lem_120 j.1 i.1 h_eq_hyp_1018 h_eq_hyp_1422 coeff_ne_zero_of_val_lem (poly_mem_lem_46 j') (ef_sl2 j').e_ne_zero hx hx0
        have hmem : ⁅e j', x⁆ ∈ rootSpace H (k.1 : H → ℂ) := by
          rw [hk']; exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (poly_mem_lem_46 j') hx
        have hsum : ((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ) =
            ((-k.1 : Weight ℂ H L) : H → ℂ) := by
          rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg, hk', neg_add]
        have hne' : rootSpace H (((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ)) ≠ ⊥ := by
          rw [hsum]; exact (-k.1).genWeightSpace_ne_bot
        have h_log_hyp_186 := matrix_linear_ne_zero_lem_120 (-j.1) (-i.1) h_eq_hyp_1018.neg h_eq_hyp_1422.neg hne'
          (by rw [Weight.coe_neg]; exact artin_galois_mem_lem_482 j') (ef_sl2 j').f_ne_zero
          (by rw [Weight.coe_neg]; exact hy) hy0
        have h_mem_hyp_2002 : ⁅f j', y⁆ ∈ rootSpace H (-(k.1 : H → ℂ)) := by
          have := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (artin_galois_mem_lem_482 j') hy
          rw [hk', neg_add]; exact this
        exact ⟨⟨_, V.lie_mem (coreArithmeticDef_2818 j') hxV, hmem, h_step_hyp_21172⟩, ⟨_, V.lie_mem (polynomial_rings_eq_lem_1896 j') hyV, h_mem_hyp_2002, h_log_hyp_186⟩⟩
    exact fun α => (main α).1


theorem matrix_linear_eq_of_supp_sum_lem_2 (b : (rootSystem H).Base) (u v : L) (t : ℂ)
    (hu : ∃ c : b.support → ℚ, u = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (core_arithmetic_eq_lem_15176 : ∃ c : b.support → ℚ, v = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (hu0 : u ≠ 0) (htv : v = t • u) : ∃ q : ℚ, t = q := by
  obtain ⟨matrix_linear_eq_lem_2250, hcu⟩ := hu
  obtain ⟨IsNormLePred22, h_exp_le_hyp_16⟩ := core_arithmetic_eq_lem_15176
  have hsum : ∑ i, ((IsNormLePred22 i : ℂ) - t * matrix_linear_eq_lem_2250 i) • (((rootSystem H).coroot i : H) : L) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hcu, ← h_exp_le_hyp_16]
    rw [htv, sub_self]
  have matrixLinearDef_1242 := Fintype.linearIndependent_iff.mp (lin_indep_supp_eq_lem b) _ hsum
  obtain ⟨i, hi⟩ : ∃ i, matrix_linear_eq_lem_2250 i ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    simp only [ne_eq, not_exists, not_not] at coeff_ne_zero_of_val_lem
    apply hu0
    rw [hcu]; simp [coeff_ne_zero_of_val_lem]
  have hci : (matrix_linear_eq_lem_2250 i : ℂ) ≠ 0 := by exact_mod_cast hi
  refine ⟨IsNormLePred22 i / matrix_linear_eq_lem_2250 i, ?_⟩
  rw [Rat.cast_div, eq_div_iff hci]
  linear_combination -(matrixLinearDef_1242 i)

end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]

theorem matrix_linear_prop_lem_1840 (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ e : ↥(LieSubalgebra.root (H := H)) → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : ↥(LieSubalgebra.root (H := H)), (γ.1 : H → ℂ) = α.1 + β.1 →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : ↥(LieSubalgebra.root (H := H)), (β.1 : H → ℂ) = -(α.1 : H → ℂ) →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L) := by
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  obtain ⟨V, hH, hR⟩ := supp_sum_exists_lem_4 b
  choose e h_mem_hyp_2844 he heN using hR
  have hnz : ∀ α : H.root, (α.1 : Weight ℂ H L).IsNonZero := fun α => H.isNonZero_coe_root α
  have h_finrank_le_hyp_130 : ∀ α : H.root, ((coroot α.1 : H) : L) ≠ 0 := by
    intro α h0
    have : coroot α.1 = 0 := Subtype.ext h0
    exact hnz α (coroot_eq_zero_iff.mp this)
  have h_mem_hyp_3188 : ∀ (x y : L) (γ : H → ℂ), x ∈ rootSpace H γ → y ∈ rootSpace H (-γ) → ⁅x, y⁆ ∈ H := by
    intro x y γ hx hy
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
    have h2 : ⁅x, y⁆ ∈ rootSpace H (0 : H → ℂ) := by rw [← add_neg_cancel γ]; exact h1
    rw [rootSpace_zero_eq] at h2
    exact h2
  have h_step_hyp_11710 : ∀ α : H.root, rootSpace H (0 : H → ℂ) ≠ ⊥ := by
    intro α h0
    have h1 : ((coroot α.1 : H) : L) ∈ rootSpace H (0 : H → ℂ) := by
      rw [rootSpace_zero_eq]; exact (coroot α.1).2
    rw [h0] at h1
    exact h_finrank_le_hyp_130 α ((LieSubmodule.mem_bot _).mp h1)
  have hneg : ∀ α : H.root, ∃ δ : H.root, (δ.1 : H → ℂ) = -(α.1 : H → ℂ) := fun α =>
    ⟨⟨-α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnz α).neg⟩⟩, Weight.coe_neg⟩
  refine ⟨e, fun α => ⟨he α, heN α⟩, ?_, ?_⟩
  · intro α β γ hγ
    have hmem : ⁅e α, e β⁆ ∈ rootSpace H (γ.1 : H → ℂ) := by
      rw [hγ]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace (he α) (he β)
    have mvpoly_poly_submodule_exists_lem_6 := toSubmodule_rootSpace_eq_span γ.1 (hnz γ) (e γ) (heN γ) (he γ)
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t • e γ = ⁅e α, e β⁆ :=
      Submodule.mem_span_singleton.mp (by rw [← mvpoly_poly_submodule_exists_lem_6]; exact hmem)
    obtain ⟨δ, hδ⟩ := hneg γ
    have h_step_hyp_46482 : e δ ∈ rootSpace H (-(γ.1 : H → ℂ)) := by rw [← hδ]; exact he δ
    have coeff_ne_zero_of_val_lem : rootSpace H ((γ.1 : H → ℂ) + (δ.1 : H → ℂ)) ≠ ⊥ := by
      rw [hδ, add_neg_cancel]; exact h_step_hyp_11710 γ
    have hu0 : ⁅e γ, e δ⁆ ≠ 0 :=
      matrix_linear_ne_zero_lem_120 γ.1 δ.1 (hnz γ) (hnz δ) coeff_ne_zero_of_val_lem (he γ) (heN γ) (he δ) (heN δ)
    have huH : ⁅e γ, e δ⁆ ∈ H := h_mem_hyp_3188 _ _ _ (he γ) h_step_hyp_46482
    have h_mem_hyp_70 : ⁅⁅e α, e β⁆, e δ⁆ ∈ H := h_mem_hyp_3188 _ _ _ hmem h_step_hyp_46482
    have huV : (matrixLinearDef_560 L).symm ⁅e γ, e δ⁆ ∈ V := V.lie_mem (h_mem_hyp_2844 γ) (h_mem_hyp_2844 δ)
    have h_mem_hyp_68 : (matrixLinearDef_560 L).symm ⁅⁅e α, e β⁆, e δ⁆ ∈ V :=
      V.lie_mem (V.lie_mem (h_mem_hyp_2844 α) (h_mem_hyp_2844 β)) (h_mem_hyp_2844 δ)
    obtain ⟨q, hq⟩ := matrix_linear_eq_of_supp_sum_lem_2 b _ _ t (hH _ huV huH) (hH _ h_mem_hyp_68 h_mem_hyp_70) hu0 (by rw [← ht, smul_lie])
    exact ⟨q, by rw [← ht, hq]⟩
  · intro α β hβ
    have h_step_hyp_7330 : e β ∈ rootSpace H (-(α.1 : H → ℂ)) := by rw [← hβ]; exact he β
    have hw : ⁅e α, e β⁆ ∈ H := h_mem_hyp_3188 _ _ _ (he α) h_step_hyp_7330
    have hcs : (⟨_, hw⟩ : H) ∈ corootSpace (α.1 : H → ℂ) :=
      (mem_corootSpace _).mpr (Submodule.subset_span ⟨e α, he α, e β, h_step_hyp_7330, rfl⟩)
    have hcs' : (⟨_, hw⟩ : H) ∈ (ℂ ∙ coroot α.1) := by
      rw [← coe_corootSpace_eq_span_singleton]; exact hcs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hcs'
    have ht' : ⁅e α, e β⁆ = t • ((coroot α.1 : H) : L) := by
      have := congrArg Subtype.val ht
      exact this.symm
    have h_mem_hyp_68 : (matrixLinearDef_560 L).symm ⁅e α, e β⁆ ∈ V := V.lie_mem (h_mem_hyp_2844 α) (h_mem_hyp_2844 β)
    have h_exists_hyp_180 : ∃ c : b.support → ℚ,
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
    obtain ⟨q, hq⟩ := matrix_linear_eq_of_supp_sum_lem_2 b _ _ t h_exists_hyp_180 (hH _ h_mem_hyp_68 hw) (h_finrank_le_hyp_130 α) ht'
    exact ⟨q, by rw [ht', hq]⟩

end

end PureShimura.MatrixLinearNs2048
