import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs664

theorem galois_prop_lem (F : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] : IsGalois F ArtinGaloisStruct462 := by
  have : IsScalarTower ℚ F ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ ArtinGaloisStruct462), eq_ratCast (algebraMap ℚ F), map_ratCast]
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F ArtinGaloisStruct462 := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois F ArtinGaloisStruct462

theorem submodule_eq_of_lin_indep_lem (F : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] {n : ℕ} (c : Fin n → ArtinGaloisStruct462)
    (hc : LinearIndependent F c) :
    Submodule.span ArtinGaloisStruct462 (Set.range fun γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462 => fun j => γ (c j)) = ⊤ := by
  classical
  have := galois_prop_lem F
  by_contra hT
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hT)
  set Rel : Set (Fin n → ArtinGaloisStruct462) :=
    {b | b ≠ 0 ∧ ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∑ j, b j * γ (c j) = 0} with core_arithmetic_eq_lem_21646
  have hex : ∃ k, ∃ b ∈ Rel, (Finset.univ.filter fun j => b j ≠ 0).card = k := by
    refine ⟨_, fun j => f (fun i => if j = i then 1 else 0), ⟨?_, fun γ => ?_⟩, rfl⟩
    · intro h
      apply core_arithmetic_eq_zero_lem_46
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · have h := hf (Submodule.subset_span ⟨γ, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h
      simpa [smul_eq_mul, mul_comm] using h
  let linear_recurrence_eq_lem_476 := Nat.find hex
  obtain ⟨b, hb, h_le_hyp_774⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ b' ∈ Rel, linear_recurrence_eq_lem_476 ≤ (Finset.univ.filter fun j => b' j ≠ 0).card :=
    fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  obtain ⟨i0, h_step_hyp_4400⟩ := Function.ne_iff.1 hb.1
  have matrix_linear_eq_zero_lem_1390 : b i0 ≠ 0 := h_step_hyp_4400
  set mvpoly_poly_eq_lem_1986 : Fin n → ArtinGaloisStruct462 := fun j => (b i0)⁻¹ * b j with hb1
  have h_step_hyp_30416 : mvpoly_poly_eq_lem_1986 i0 = 1 := inv_mul_cancel₀ matrix_linear_eq_zero_lem_1390
  have h_step_hyp_46996 : ∀ j, b j = 0 → mvpoly_poly_eq_lem_1986 j = 0 := fun j h => by simp [hb1, h]
  have h_step_hyp_49638 : ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∑ j, mvpoly_poly_eq_lem_1986 j * γ (c j) = 0 := fun γ => by
    simp only [hb1, mul_assoc, ← Finset.mul_sum, hb.2 γ, mul_zero]
  have hfix : ∀ (δ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) j, δ (mvpoly_poly_eq_lem_1986 j) = mvpoly_poly_eq_lem_1986 j := by
    intro δ
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    set polynomial_rings_eq_lem_4406 : Fin n → ArtinGaloisStruct462 := fun j => mvpoly_poly_eq_lem_1986 j - δ (mvpoly_poly_eq_lem_1986 j) with hb2
    have h_ne_zero_hyp_1650 : polynomial_rings_eq_lem_4406 ≠ 0 := by
      obtain ⟨j, hj⟩ := coeff_ne_zero_of_val_lem
      exact Function.ne_iff.2 ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
    have h_step_hyp_4810 : ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∑ j, polynomial_rings_eq_lem_4406 j * γ (c j) = 0 := by
      intro γ
      have h1 := h_step_hyp_49638 γ
      have h2 := congrArg δ (h_step_hyp_49638 (γ.trans δ.symm))
      simp only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply] at h2
      simp only [hb2, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hlt : (Finset.univ.filter fun j => polynomial_rings_eq_lem_4406 j ≠ 0).card < linear_recurrence_eq_lem_476 := by
      show _ < Nat.find hex
      rw [← h_le_hyp_774]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i0, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hj h
        apply hj
        simp [hb2, h_step_hyp_46996 j h]
      · simp [matrix_linear_eq_zero_lem_1390]
      · simp [hb2, h_step_hyp_30416]
    exact absurd (artin_galois_exists_of_submodule_matrix_lem polynomial_rings_eq_lem_4406 ⟨h_ne_zero_hyp_1650, h_step_hyp_4810⟩) (not_le.2 hlt)
  have hmem : ∀ j, ∃ a : F, algebraMap F ArtinGaloisStruct462 a = mvpoly_poly_eq_lem_1986 j := fun j => by
    have : mvpoly_poly_eq_lem_1986 j ∈ (⊥ : IntermediateField F ArtinGaloisStruct462) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 (fun δ => hfix δ j)
    exact IntermediateField.mem_bot.1 this
  choose a ha using hmem
  have hsum : ∑ j, a j • c j = 0 := by
    have := h_step_hyp_49638 AlgEquiv.refl
    simpa [Algebra.smul_def, ha] using this
  have h0 := ha i0
  rw [Fintype.linearIndependent_iff.1 hc a hsum i0, map_zero, h_step_hyp_30416] at h0
  exact zero_ne_one h0

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F ArtinGaloisStruct462] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F ArtinGaloisStruct462 K]

theorem schemes_curves_eq_lem_898 [NumberField F] (hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤) (f : K) :
    ∃ a : ArtinGaloisStruct462 →₀ K₀, f = a.sum fun c k => algebraMap ArtinGaloisStruct462 K c * algebraMap K₀ K k := by
  have := galois_prop_lem F
  have halg : ∀ x ∈ Set.range (algebraMap ArtinGaloisStruct462 K), IsAlgebraic K₀ x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsAlgebraic F c := Algebra.IsAlgebraic.isAlgebraic c
    exact (hc.algHom (IsScalarTower.toAlgHom F ArtinGaloisStruct462 K)).tower_top K₀
  have htop : IntermediateField.adjoin K₀ (Set.range (algebraMap ArtinGaloisStruct462 K)) = ⊤ := by
    set L := IntermediateField.adjoin K₀ (Set.range (algebraMap ArtinGaloisStruct462 K)) with hL
    let L' : IntermediateField ArtinGaloisStruct462 K := L.toSubfield.toIntermediateField fun c =>
      IntermediateField.subset_adjoin K₀ _ ⟨c, rfl⟩
    have hle : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact L.algebraMap_mem k
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ L' := hle (hadj ▸ IntermediateField.mem_top)
    exact hx
  have hf : f ∈ Algebra.adjoin K₀ (Set.range (algebraMap ArtinGaloisStruct462 K)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, htop]
    simp
  have polynomial_rings_eq_lem_148 : (Submonoid.closure (Set.range (algebraMap ArtinGaloisStruct462 K)) : Set K) =
      Set.range (algebraMap ArtinGaloisStruct462 K) := by
    refine le_antisymm ?_ Submonoid.subset_closure
    intro x hx
    have := (Submonoid.closure_le (S := (algebraMap ArtinGaloisStruct462 K).rangeS.toSubmonoid)).2
      (fun y hy => hy) hx
    exact this
  have hf' : f ∈ Submodule.span K₀ (Set.range (algebraMap ArtinGaloisStruct462 K)) := by
    have := (Subalgebra.mem_toSubmodule _).2 hf
    rwa [Algebra.adjoin_eq_span, polynomial_rings_eq_lem_148] at this
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  refine ⟨a, ?_⟩
  rw [← ha]
  simp only [Finsupp.sum, Algebra.smul_def, mul_comm]

theorem lin_indep_sum_exists_lem_2 [NumberField F] (hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤)
    (f : K) :
    ∃ (m : ℕ) (b : Fin m → ArtinGaloisStruct462) (k : Fin m → K₀), LinearIndependent F b ∧
      f = ∑ l, algebraMap ArtinGaloisStruct462 K (b l) * algebraMap K₀ K (k l) := by
  obtain ⟨a, rfl⟩ := schemes_curves_eq_lem_898 (F := F) hadj f
  set C := Submodule.span F (a.support : Set ArtinGaloisStruct462)
  have : FiniteDimensional F C := FiniteDimensional.span_finset F a.support
  let matrix_det_ne_zero_of_lin_indep_lem_4 := Module.finBasis F C
  have hmem : ∀ c : a.support, (c : ArtinGaloisStruct462) ∈ C := fun c => Submodule.subset_span c.2
  let r : a.support → Fin (Module.finrank F C) → F := fun c => matrix_det_ne_zero_of_lin_indep_lem_4.repr ⟨c, hmem c⟩
  refine ⟨_, fun l => (matrix_det_ne_zero_of_lin_indep_lem_4 l : ArtinGaloisStruct462), fun l => ∑ c : a.support, r c l • a c, ?_, ?_⟩
  · exact matrix_det_ne_zero_of_lin_indep_lem_4.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  · have hc : ∀ c : a.support,
        (c : ArtinGaloisStruct462) = ∑ l, algebraMap F ArtinGaloisStruct462 (r c l) * (matrix_det_ne_zero_of_lin_indep_lem_4 l : ArtinGaloisStruct462) := by
      intro c
      have := congrArg Subtype.val (matrix_det_ne_zero_of_lin_indep_lem_4.sum_repr ⟨c, hmem c⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
    simp only [hc]
    simp only [map_sum, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end SchemesCurvesNs664

namespace SchemesCurvesNs664

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F ArtinGaloisStruct462] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F ArtinGaloisStruct462 K]

theorem schemes_curves_eq_lem_3104 (hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame ArtinGaloisStruct462 K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : ArtinGaloisStruct462 ≃+* ArtinGaloisStruct462)
    (h_step_hyp_57380 : ∀ c, σ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ c))
    (h_le_hyp_11494 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (x : K) :
    X.D (σ x) = σ (X.D x) := by
  let S : Subfield K :=
    { carrier := {x | X.D (σ x) = σ (X.D x)}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
        simp only [smul_eq_mul, map_add, map_mul]
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp only [map_neg, hx]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
        simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  let E : IntermediateField ArtinGaloisStruct462 K := S.toIntermediateField fun c => by
    show X.D (σ _) = σ (X.D _)
    rw [h_step_hyp_57380, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  have hle : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show X.D (σ _) = σ (X.D _)
    rw [h_le_hyp_11494, hD, h_le_hyp_11494]
  have hx : x ∈ E := hle (hadj ▸ IntermediateField.mem_top)
  exact hx

theorem artin_galois_eq_lem_1044 {P Q : Place ArtinGaloisStruct462 K} (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem invariant (hL : LinearRecurrenceNs64) [MatrixLinearNs232 ArtinGaloisStruct462 K]
    (hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame ArtinGaloisStruct462 K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : ArtinGaloisStruct462 ≃+* ArtinGaloisStruct462)
    (h_step_hyp_57380 : ∀ c, σ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ c))
    (h_le_hyp_11494 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (w : ℕ) (f : K)
    (hf : f ∈ X.R w 0) : σ f ∈ X.R w 0 := by
  have hcomm := schemes_curves_eq_lem_3104 hadj X d hD σ γ h_step_hyp_57380 h_le_hyp_11494
  let φ : CoreArithmeticValuesNs2 ArtinGaloisStruct462 K K := ⟨σ, γ, h_step_hyp_57380⟩
  let ψ : CoreArithmeticValuesNs2 ArtinGaloisStruct462 K K := ⟨σ.symm, γ.symm, fun c => by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, h_step_hyp_57380, RingEquiv.apply_symm_apply]⟩
  have h_step_hyp_16948 : ∀ Q : Place ArtinGaloisStruct462 K, (Q.convex_measure_le_lem_14 ψ).convex_measure_le_lem_14 φ = Q := fun Q => by
    apply artin_galois_eq_lem_1044
    ext x
    simp [Place.convex_measure_le_lem_14, ValuationSubring.mem_comap, φ, ψ]
  have hK : ∀ P : Place ArtinGaloisStruct462 K, X.K (P.convex_measure_le_lem_14 φ) = X.K P := by
    intro P
    obtain ⟨z, hz⟩ := hL.val_fld_3306 ArtinGaloisStruct462 K P
    have h1 := (hL.val_fld_4910 ArtinGaloisStruct462 K K φ P z).1
    have h2 := (hL.val_fld_4910 ArtinGaloisStruct462 K K φ P (X.D z)).1
    rw [hL.val_fld_2682 ArtinGaloisStruct462 K X P z hz, hL.val_fld_2682 ArtinGaloisStruct462 K X (P.convex_measure_le_lem_14 φ) (σ z) (h1.trans hz)]
    rw [hcomm]
    exact congrArg Neg.neg h2
  have e : X.R w 0 = matrixDef_200 ArtinGaloisStruct462 ((w : ℤ) • X.K + 0) := rfl
  rw [e, hL.val_fld_2362 ArtinGaloisStruct462 K] at hf ⊢
  intro Q
  obtain ⟨P, rfl⟩ : ∃ P : Place ArtinGaloisStruct462 K, P.convex_measure_le_lem_14 φ = Q := ⟨_, h_step_hyp_16948 Q⟩
  have hP := hf P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    smul_eq_mul, hK] at hP ⊢
  unfold Place.suppSumProdDef at hP ⊢
  have h1 := (hL.val_fld_4910 ArtinGaloisStruct462 K K φ P f).1
  rcases hP with h | h
  · left
    show σ f = 0
    rw [h, map_zero]
  · right
    exact h.trans_eq h1.symm

end

end SchemesCurvesNs664

theorem SchemesCurvesNs664 : IsSchemesCurvesEqPred366 := by
  intro hL hG h_step_hyp_21180 F K₀ _ _ _ _ h_mem_hyp_2840 K _ _ _ _ _ _ _ _ X d hadj hx hD w
  obtain ⟨⟨ρ, h_step_hyp_26342, h_lt_hyp_894⟩, -, hind⟩ := hG F K₀ h_mem_hyp_2840 K X d hadj hx hD
  have hreg : ∀ (w : ℕ) φ, MatrixLinearNs2330 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 :=
    h_step_hyp_21180 F K₀ h_mem_hyp_2840 K X d hadj hx hD
  have h_mem_hyp_2074 : ∀ w : ℕ,
      X.R w 0 = Submodule.span ArtinGaloisStruct462 (algebraMap K₀ K '' {φ | MatrixLinearNs2330 d w φ}) := by
    intro w
    apply le_antisymm
    · intro f hf
      obtain ⟨m, b, k, hb, rfl⟩ := SchemesCurvesNs664.lin_indep_sum_exists_lem_2 (F := F) hadj f
      have hk : ∀ l, algebraMap K₀ K (k l) ∈ X.R w 0 := by
        intro l
        let PolynomialRingsNs1332 : (Fin m → ArtinGaloisStruct462) →ₗ[ArtinGaloisStruct462] K :=
          ∑ l, (LinearMap.proj l).smulRight (algebraMap K₀ K (k l))
        have h_eq_hyp_8506 : ∀ v, PolynomialRingsNs1332 v = ∑ l, algebraMap ArtinGaloisStruct462 K (v l) * algebraMap K₀ K (k l) := by
          intro v
          simp [PolynomialRingsNs1332, Algebra.smul_def]
        have hle :
            Submodule.span ArtinGaloisStruct462 (Set.range fun γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462 => fun j => γ (b j)) ≤
            (X.R w 0).comap PolynomialRingsNs1332 := by
          rw [Submodule.span_le]
          rintro _ ⟨γ, rfl⟩
          show PolynomialRingsNs1332 _ ∈ X.R w 0
          rw [h_eq_hyp_8506]
          have := SchemesCurvesNs664.invariant hL hadj X d hD (ρ γ) γ.toRingEquiv (fun c => h_step_hyp_26342 γ c)
            (h_lt_hyp_894 γ) w _ hf
          simpa [map_sum, map_mul, h_step_hyp_26342, h_lt_hyp_894] using this
        rw [SchemesCurvesNs664.submodule_eq_of_lin_indep_lem F b hb] at hle
        have := hle (Submodule.mem_top (x := Pi.single l 1))
        simpa [h_eq_hyp_8506, Pi.single_apply] using this
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, (hreg w (k l)).2 (hk l), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hreg w φ).1 hφ
  have hgen : finrank ArtinGaloisStruct462 (X.R 1 0) = genus ArtinGaloisStruct462 K := by
    have h_eq_hyp_1778 := hL.val_fld_1850 ArtinGaloisStruct462 K X X.K
    have h_ne_zero_hyp_1494 := hL.val_fld_2456 ArtinGaloisStruct462 K X
    have h0 : finrank ArtinGaloisStruct462 (matrixDef_200 ArtinGaloisStruct462 (X.K - X.K)) = 1 := by
      rw [sub_self]
      have hle := hL.val_fld_3262 ArtinGaloisStruct462 K 0 (by simp [SchemesCurvesNs8.deg_ne_lem])
      have : FiniteDimensional ArtinGaloisStruct462 (matrixDef_200 ArtinGaloisStruct462 (0 : SchemesCurvesNs8 ArtinGaloisStruct462 K)) := hL.val_fld_3990 ArtinGaloisStruct462 K 0
      have hpos : 0 < finrank ArtinGaloisStruct462 (matrixDef_200 ArtinGaloisStruct462 (0 : SchemesCurvesNs8 ArtinGaloisStruct462 K)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨1, (hL.val_fld_2362 ArtinGaloisStruct462 K 0 1).2 fun P => Or.inr ?_⟩, ?_⟩
        · have := hL.val_fld_270 ArtinGaloisStruct462 K P 1 one_ne_zero
          rw [map_one] at this
          simp [this]
        · intro h
          exact one_ne_zero (congrArg Subtype.val h)
      simp [SchemesCurvesNs8.deg_ne_lem] at hle
      omega
    have hX : X.R 1 0 = matrixDef_200 ArtinGaloisStruct462 X.K := by simp [Frame.R]
    rw [hX]
    rw [h0] at h_eq_hyp_1778
    omega
  refine ⟨h_mem_hyp_2074 w, hgen, fun hw hg => ?_⟩
  set g := genus ArtinGaloisStruct462 K with h_step_hyp_50890
  let ιF : K₀ →ₗ[F] K := (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  let S : Submodule F K₀ := ((X.R w 0).restrictScalars F).comap ιF
  have hS : ∀ φ, φ ∈ S ↔ MatrixLinearNs2330 d w φ := fun φ => (hreg w φ).symm
  have : FiniteDimensional ArtinGaloisStruct462 (X.R w 0) := hL.val_fld_3990 ArtinGaloisStruct462 K _
  have h_finrank_submodule_eq_hyp : finrank ArtinGaloisStruct462 (X.R w 0) = dim g w := by
    have e : X.R w 0 = matrixDef_200 ArtinGaloisStruct462 ((w : ℤ) • X.K + 0) := rfl
    have IsPolyCoeffNatDegLePred6 : ((w : ℤ) • X.K + 0).deg_ne_lem = w * (2 * g - 2) := by
      rw [add_zero, ← hL.val_fld_2456 ArtinGaloisStruct462 K X]
      simp only [SchemesCurvesNs8.deg_ne_lem]
      rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]
    have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
    have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have := hL.val_fld_3828 ArtinGaloisStruct462 K ((w : ℤ) • X.K + 0) (by
      rw [IsPolyCoeffNatDegLePred6]
      nlinarith [mul_le_mul_of_nonneg_right hw' (show (0 : ℤ) ≤ 2 * g - 2 by linarith)])
    rw [IsPolyCoeffNatDegLePred6] at this
    rw [e]
    show finrank ArtinGaloisStruct462 (matrixDef_200 ArtinGaloisStruct462 _) = (2 * w - 1) * (g - 1)
    zify [show 1 ≤ 2 * w by omega, show 1 ≤ g by omega]
    rw [this]
    ring
  have hbound : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → (∀ i, e i ∈ S) →
      N ≤ finrank ArtinGaloisStruct462 (X.R w 0) := by
    intro N e he hS'
    have hi := hind N e he
    let v : Fin N → X.R w 0 := fun i => ⟨algebraMap K₀ K (e i), hS' i⟩
    have hcomp : algebraMap K₀ K ∘ e = (X.R w 0).subtype ∘ v := rfl
    rw [hcomp] at hi
    have core_arithmetic_eq_lem_15176 : LinearIndependent ArtinGaloisStruct462 v := LinearIndependent.of_comp _ hi
    simpa using core_arithmetic_eq_lem_15176.fintype_card_le_finrank
  have hfin : FiniteDimensional F S := by
    let artinGaloisDef_1354 := Basis.ofVectorSpace F S
    have : Finite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let em := Infinite.natEmbedding (Basis.ofVectorSpaceIndex F S)
      let e : Fin (finrank ArtinGaloisStruct462 (X.R w 0) + 1) → K₀ := fun j => (artinGaloisDef_1354 (em j) : K₀)
      have he : LinearIndependent F e :=
        (artinGaloisDef_1354.linearIndependent.comp _ (em.injective.comp Fin.val_injective)).map' S.subtype
          (Submodule.ker_subtype S)
      have := hbound _ e he (fun j => (artinGaloisDef_1354 (em j)).2)
      omega
    exact Module.Finite.of_basis artinGaloisDef_1354
  let matrix_det_ne_zero_of_lin_indep_lem_4 := Module.finBasis F S
  let e0 : Fin (finrank F S) → K₀ := fun i => (matrix_det_ne_zero_of_lin_indep_lem_4 i : K₀)
  have he0 : LinearIndependent F e0 := matrix_det_ne_zero_of_lin_indep_lem_4.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have h_eq_hyp_7794 : Submodule.span F (Set.range e0) = S := by
    have : Set.range e0 = S.subtype '' Set.range matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, matrix_det_ne_zero_of_lin_indep_lem_4.span_eq, Submodule.map_top, Submodule.range_subtype]
  have h_val_hyp_138 : finrank F S ≤ finrank ArtinGaloisStruct462 (X.R w 0) := hbound _ e0 he0 (fun i => (matrix_det_ne_zero_of_lin_indep_lem_4 i).2)
  have h_sum_hyp_116 : finrank ArtinGaloisStruct462 (X.R w 0) ≤ finrank F S := by
    have : FiniteDimensional ArtinGaloisStruct462 (Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K ∘ e0))) :=
      FiniteDimensional.span_of_finite ArtinGaloisStruct462 (Set.finite_range _)
    have hsub : X.R w 0 ≤ Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K ∘ e0)) := by
      rw [h_mem_hyp_2074 w, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      have h_step_hyp_32750 : φ ∈ Submodule.span F (Set.range e0) := by rw [h_eq_hyp_7794]; exact (hS φ).2 hφ
      have hm : ιF φ ∈ (Submodule.span F (Set.range e0)).map ιF :=
        Submodule.mem_map_of_mem h_step_hyp_32750
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact Submodule.span_le_restrictScalars F ArtinGaloisStruct462 _ hm
    calc finrank ArtinGaloisStruct462 (X.R w 0)
        ≤ finrank ArtinGaloisStruct462 (Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K ∘ e0))) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin (finrank F S)) := finrank_range_le_card _
      _ = finrank F S := Fintype.card_fin _
  have hN : finrank F S = dim g w := by rw [← h_finrank_submodule_eq_hyp]; omega
  have hsurj : Function.Surjective (Fin.cast hN.symm) := fun i => ⟨Fin.cast hN i, by simp⟩
  refine ⟨e0 ∘ Fin.cast hN.symm, he0.comp _ (Fin.cast_injective _), fun φ => ?_⟩
  rw [hsurj.range_comp, h_eq_hyp_7794, hS]

end Arithmetic2.Parshin.Scheme
