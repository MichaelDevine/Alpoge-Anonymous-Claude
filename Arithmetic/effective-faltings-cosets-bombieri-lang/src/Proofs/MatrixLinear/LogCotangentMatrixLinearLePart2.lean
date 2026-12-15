module
public import Proofs.MatrixLinear.LogCotangentLinIndep88
public import Proofs.PolynomialRings.MatrixLinearNs1694MvpolyPolyMvpoly
public import Proofs.MatrixLinear.MatrixLinearNs1694MatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace MatrixLinearNs1694

theorem matrix_linear_le_of_mvpoly_poly_lem_34 {E K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Finite n] (ξ : n → K) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) := by
  classical
  set tensorLiouvilleDef_74 := IntermediateField.adjoin E (Set.range x)
  let x' : n → tensorLiouvilleDef_74 := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : tensorLiouvilleDef_74, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have mvpoly_poly_coeff_eq_lem_106 : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val tensorLiouvilleDef_74) = tensorLiouvilleDef_74 := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L) ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val tensorLiouvilleDef_74) := by
      rw [mvpoly_poly_coeff_eq_lem_106]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) tensorLiouvilleDef_74 := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, primeSpectrumIdealPrimeDef, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  choose g hg using fun a : t => primeSpectrumIdealPrimeDef a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val tensorLiouvilleDef_74) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set h_eq_hyp_3326 := IntermediateField.adjoin E (Set.range ξ)
  let val_fld_48 : n → h_eq_hyp_3326 := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have h_supp_mem_hyp_46 : AlgebraicIndependent E (val_fld_48 ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval ξ (rename g p) = 0 := by
      have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 h_eq_hyp_3326.val (val_fld_48 ∘ g) p
      rw [hp, map_zero] at this
      rw [aeval_rename]
      exact this
    have := h _ h1
    rwa [aeval_rename] at this
  rw [← hB.cardinalMk_eq_trdeg]
  exact h_supp_mem_hyp_46.cardinalMk_le_trdeg

theorem matrix_linear_eq_of_inj_lem_50 {E K L M : Type} [Field E] [CharZero E] [Field K] [Field L] [Field M] [Algebra E K]
    [Algebra E L] [Algebra E M] (i : K →ₐ[E] M) (j : L →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) (IsSchemesCurvesEqPred226 : Derivation E K K)
    (absDef_460 : Derivation E L L) : ∃ D : Derivation E M M, (∀ a, D (i a) = i (IsSchemesCurvesEqPred226 a)) ∧ ∀ c, D (j c) = j (absDef_460 c) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis E L
  obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (C := M) (K := M)
    (matrix_linear_eq_of_inj_lem_6 i j hi hs.1 hs'.1) (Sum.elim (fun t => i (IsSchemesCurvesEqPred226 t)) fun t => j (absDef_460 t))
  refine ⟨D, fun a => ?_, fun c => ?_⟩
  · let _ : Algebra K M := i.toRingHom.toAlgebra
    have : IsScalarTower E K M := .of_algebraMap_eq fun c => (i.commutes c).symm
    have witt_subspace_eq_zero_lem_174 : D.compAlgebraMap K - (Algebra.linearMap K M).compDer IsSchemesCurvesEqPred226 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 _ ?_ (hs.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (i t) = i (IsSchemesCurvesEqPred226 t) := by simpa using hD (Sum.inl t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E K M => d a) witt_subspace_eq_zero_lem_174
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  · let _ : Algebra L M := j.toRingHom.toAlgebra
    have : IsScalarTower E L M := .of_algebraMap_eq fun c => (j.commutes c).symm
    have witt_subspace_eq_zero_lem_174 : D.compAlgebraMap L - (Algebra.linearMap L M).compDer absDef_460 = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 _ ?_ (hs'.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (j t) = j (absDef_460 t) := by simpa using hD (Sum.inr t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E L M => d c) witt_subspace_eq_zero_lem_174
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this

variable (S : MatrixLinearNs708) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem matrix_linear_eq_zero_lem_1352 (δ : S.G.CoreArithmeticNs62 L) : S.artinGaloisDef_1510 0 δ = 0 := by
  obtain ⟨o, ζ, h_step_hyp_47580, hζ⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous δ
  funext a
  rw [MatrixLinearNs708.artinGaloisDef_1510, S.G.zmod_eq_lem_400 S.homogeneous a _ hζ h_step_hyp_47580]
  simp [PolynomialRingsNs1216.value_2]

end MatrixLinearNs1694

theorem matrix_linear_eq_lem_8852 : MatrixLinearNs1694 := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen polynomial_rings_eq_lem_148 h_step_hyp_60558 h_norm_lt_hyp_6 D'
  classical
  obtain ⟨o, ξ, hξ, hP, h_step_hyp_46490⟩ := id hgen
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E K L
  let WP := MatrixLinearNs2620.derivDef_96 (E := S.E) S.ω o ξ
  have h_step_hyp_47752 : ∀ D, S.artinGaloisDef_1510 D P = WP D := fun D => funext fun a =>
    S.G.zmod_eq_lem_400 S.homogeneous a (D.restrictScalars S.k) hP hξ
  have h_step_hyp_20602 : Function.Injective WP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro D hD
    rw [LinearMap.mem_ker] at hD
    have hl := S.spanning K o ξ hξ (D.restrictScalars S.k) fun a => congrFun hD a
    rw [Submodule.mem_bot]
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply]
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hl l)
      (isAlgebraic_algebraMap (⟨f, h_step_hyp_46490 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  obtain ⟨m, e, σ, he, h_step_hyp_48218, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (LinearMap.range WP)
  choose CoreArithmeticNs3580 hDs using fun s => LinearMap.mem_range.1 (he s)
  obtain ⟨n, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := K) h_step_hyp_46490
  obtain ⟨bas, -⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (C := K) (K := K) hy
  have hnm : n ≤ m := by
    refine MatrixLinearNs1926.matrix_linear_le_of_lin_indep_submodule_lem
      (bas.linearIndependent.map' WP (LinearMap.ker_eq_bot.mpr h_step_hyp_20602)) e fun t => ?_
    show WP (bas t) ∈ _
    rw [mvpoly_poly_submodule_exists_lem_6 _ (LinearMap.mem_range_self WP (bas t))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨Q, hQ⟩ : ∃ Q, S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ = Q := ⟨_, rfl⟩
  have hPQ := MatrixLinearNs1694.polynomial_rings_prop_lem_1770 S P δ polynomial_rings_eq_lem_148 i j
  rw [hQ] at hPQ
  obtain ⟨b, ξ₁, x, h_step_hyp_41966, hQx, h_step_hyp_39774, hxc, hspec⟩ := hPQ.convex_measure_exists_lem_112 S.homogeneous
  have h_has_deriv_hyp_4 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) ≤ n := by
    have := MatrixLinearNs1694.matrix_linear_le_of_mvpoly_poly_lem_34 ξ₁ x hspec
    rwa [MatrixLinearNs708.CoreArithmeticNs18.artin_galois_eq_lem_5068 S hgen h_step_hyp_41966 h_step_hyp_39774.2.1, IntermediateField.topEquiv.trdeg_eq,
      ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin] at this
  let F := IntermediateField.adjoin S.E (Set.range x)
  let polynomial_rings_eq_lem_7034 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
  have hxF : IntermediateField.adjoin S.E (Set.range polynomial_rings_eq_lem_7034) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨h_step_hyp_52440, artinGaloisDef_1050, polynomial_rings_eq_lem_5492⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := F) hxF
  obtain ⟨artin_galois_exists_lem_346, h_step_hyp_53994⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (C := F) (K := F) polynomial_rings_eq_lem_5492
  have h_ne_zero_hyp_980 : h_step_hyp_52440 ≤ n := by
    have h1 := polynomial_rings_eq_lem_5492.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans_le h_has_deriv_hyp_4
  obtain ⟨w, hw⟩ : ∃ w : Fin h_step_hyp_52440 → Fin S.ω.g → M, w = fun u a => F.val (S.ω.value_2 a b polynomial_rings_eq_lem_7034 (artin_galois_exists_lem_346 u)) := ⟨_, rfl⟩
  have hV : ∀ D : Derivation S.E M M, S.artinGaloisDef_1510 D Q ∈ Submodule.span M (Set.range w) := by
    intro D
    have h2 : S.artinGaloisDef_1510 D Q = fun a => S.ω.value_2 a b (fun l => F.val (polynomial_rings_eq_lem_7034 l)) D :=
      funext fun a => S.G.zmod_eq_lem_400 S.homogeneous a _ hQx hxc
    rw [h2, hw]
    exact MatrixLinearNs1926.matrix_linear_prop_of_submodule_lem_52 S.ω b polynomial_rings_eq_lem_7034 polynomial_rings_eq_lem_5492 (fun u => artin_galois_exists_lem_346 u) h_step_hyp_53994 F.val D
  have h_step_hyp_62688 : ∀ (IsSchemesCurvesEqPred226 : Derivation S.E K K) (absDef_460 : Derivation S.E L L) (D : Derivation S.E M M),
      (∀ a, D (i a) = i (IsSchemesCurvesEqPred226 a)) → (∀ c, D (j c) = j (absDef_460 c)) →
      S.artinGaloisDef_1510 D Q = fun a => i (S.artinGaloisDef_1510 IsSchemesCurvesEqPred226 P a) + j (S.artinGaloisDef_1510 absDef_460 δ a) := by
    intro IsSchemesCurvesEqPred226 absDef_460 D h_le_hyp_12454 h_norm_hyp_46
    rw [← hQ]
    funext a
    simp only [MatrixLinearNs708.artinGaloisDef_1510, map_add]
    rw [S.G.abelian_heights_eq_lem_336 S.homogeneous (i.restrictScalars S.k) a (IsSchemesCurvesEqPred226.restrictScalars S.k) (D.restrictScalars S.k)
      (fun t => h_le_hyp_12454 t) P, S.G.abelian_heights_eq_lem_336 S.homogeneous (j.restrictScalars S.k) a (absDef_460.restrictScalars S.k)
      (D.restrictScalars S.k) (fun t => h_norm_hyp_46 t) δ]
    rfl
  have hu : ∀ s, (fun a => i (e s a)) ∈ Submodule.span M (Set.range w) := by
    intro s
    obtain ⟨D, h_le_hyp_12454, h_norm_hyp_46⟩ := MatrixLinearNs1694.matrix_linear_eq_of_inj_lem_50 i j hi (CoreArithmeticNs3580 s) 0
    have h1 := h_step_hyp_62688 (CoreArithmeticNs3580 s) 0 D h_le_hyp_12454 h_norm_hyp_46
    rw [MatrixLinearNs1694.matrix_linear_eq_zero_lem_1352 S, h_step_hyp_47752, hDs] at h1
    have h3 : (fun a => i (e s a)) = S.artinGaloisDef_1510 D Q := by
      rw [h1]
      funext a
      simp
    rw [h3]
    exact hV D
  have hind : LinearIndependent M (fun s a => i (e s a)) :=
    MatrixLinearNs1926.lin_indep_prop_lem_88 (σ := σ) fun s s' => by
      show i (e s (σ s')) = _
      rw [h_step_hyp_48218]
      split_ifs <;> simp
  obtain ⟨D, h_le_hyp_12454, h_norm_hyp_46⟩ := MatrixLinearNs1694.matrix_linear_eq_of_inj_lem_50 i j hi 0 D'
  have hxV := hV D
  rw [h_step_hyp_62688 0 D' D h_le_hyp_12454 h_norm_hyp_46, MatrixLinearNs1694.matrix_linear_eq_zero_lem_1352 S] at hxV
  generalize core_arithmetic_eq_lem_15176 : S.artinGaloisDef_1510 D' δ = v at hxV ⊢
  have h_mem_hyp_364 : (fun a => j (v a)) ∈ Submodule.span M (Set.range w) := by simpa using hxV
  have hxu : (fun a => j (v a)) ∈ Submodule.span M (Set.range fun s a => i (e s a)) := by
    by_contra hx
    have hcons := linearIndependent_fin_cons.2 ⟨hind, hx⟩
    have hle := MatrixLinearNs1926.matrix_linear_le_of_lin_indep_submodule_lem hcons w fun s => by
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using h_mem_hyp_364
      · simpa using hu s
    omega
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hxu
  have hμs : ∀ s, μ s = j (v (σ s)) := by
    intro s
    have := congrFun hμ (σ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.sum_eq_single s]
    · rw [h_step_hyp_48218, if_pos rfl, map_one, mul_one]
    · intro s' _ hs'
      rw [h_step_hyp_48218, if_neg hs', map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have h_step_hyp_23104 : ∀ a, j (v a) = ∑ s, j (v (σ s)) * i (e s a) := by
    intro a
    have := congrFun hμ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμs] at this
    exact this.symm
  let B := Submodule.span S.E (Set.range v)
  haveI : Module.Finite S.E B := FiniteDimensional.span_of_finite S.E (Set.finite_range v)
  let core_arithmetic_le_lem_3520 := Module.finBasis S.E B
  let l : Fin (Module.finrank S.E B) → L := fun u => (core_arithmetic_le_lem_3520 u : L)
  have hl : LinearIndependent S.E l := core_arithmetic_le_lem_3520.linearIndependent.map' B.subtype (Submodule.ker_subtype B)
  let d : Fin S.ω.g → Fin (Module.finrank S.E B) → S.E := fun a => core_arithmetic_le_lem_3520.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  have h_eq_hyp_6104 : ∀ a, v a = ∑ u, d a u • l u := fun a => by
    have := congrArg Subtype.val (core_arithmetic_le_lem_3520.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this.symm
  have h_step_hyp_40776 : ∀ a u, algebraMap S.E K (d a u) = ∑ s, d (σ s) u • e s a := by
    intro a
    have e1 : j (v a) = ∑ u, algebraMap S.E M (d a u) * j (l u) := by
      rw [h_eq_hyp_6104 a, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Algebra.smul_def]
    have e2 : ∀ s, j (v (σ s)) * i (e s a) = ∑ u, (d (σ s) u • i (e s a)) * j (l u) := by
      intro s
      rw [h_eq_hyp_6104 (σ s), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]
    have matrix_linear_eq_lem_9940 := h_step_hyp_23104 a
    rw [e1] at matrix_linear_eq_lem_9940
    simp only [e2] at matrix_linear_eq_lem_9940
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at matrix_linear_eq_lem_9940
    have hs : ∑ u, i (algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) * j (l u) = 0 := by
      rw [← matrix_linear_eq_lem_9940]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, i.commutes]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
    have h0 := MatrixLinearNs1694.matrix_linear_eq_zero_of_lin_indep_inj_lem i j hi hl
      (κ := fun u => algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) hs
    intro u
    exact sub_eq_zero.1 (congrFun h0 u)
  have hN : ∀ u, ∃ D : Derivation S.E K K, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (d a u) := by
    intro u
    refine ⟨∑ s, algebraMap S.E K (d (σ s) u) • CoreArithmeticNs3580 s, ?_⟩
    rw [h_step_hyp_47752, map_sum]
    funext a
    simp only [map_smul, hDs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_hyp_40776 a u]
    simp [Algebra.smul_def]
  have h_le_hyp_11608 : ∀ u, ∑ a, h_step_hyp_60558 a * d a u = 0 := fun u => h_norm_lt_hyp_6 (fun a => d a u) (hN u)
  calc ∑ a, h_step_hyp_60558 a • v a = ∑ a, h_step_hyp_60558 a • ∑ u, d a u • l u := by simp only [← h_eq_hyp_6104]
    _ = ∑ u, (∑ a, h_step_hyp_60558 a * d a u) • l u := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [h_le_hyp_11608]

end Corollaries.LogCotangent
