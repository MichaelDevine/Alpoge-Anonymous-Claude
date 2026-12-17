import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.General.AuxLemmas35
import Proofs.Weierstrass.WeierstrassPolyMatrix
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.Convex.ConvexIntermediateFieldPoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs15

open aux_sym_1422 (complexDef_349 complexDef_637 aux_sym_4014)

noncomputable section

theorem aux_lem_17733 {F E M ι : Type} [Field F] [Field E] [Field M] [IsAlgClosed M]
    [Algebra F E] (f : F →+* M) {b : ι → E} (hb : AlgebraicIndependent F b)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E) (t : ι → M)
    (ht : Function.Injective (MvPolynomial.eval₂Hom f t)) :
    ∃ φ : E →+* M, (∀ c : F, φ (algebraMap F E c) = f c) ∧ ∀ i, φ (b i) = t i := by
  let _ : Algebra F M := f.toAlgebra
  let ψ : Algebra.adjoin F (Set.range b) →ₐ[F] M :=
    (MvPolynomial.aeval t).comp hb.aevalEquiv.symm.toAlgHom
  have hψ : Function.Injective ψ := by
    intro u v huv
    exact hb.aevalEquiv.symm.injective (ht huv)
  let _ : Algebra (Algebra.adjoin F (Set.range b)) M := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower F (Algebra.adjoin F (Set.range b)) M :=
    IsScalarTower.of_algebraMap_eq (fun c => (ψ.commutes c).symm)
  have _ : FaithfulSMul (Algebra.adjoin F (Set.range b)) M :=
    (faithfulSMul_iff_algebraMap_injective _ M).2 hψ
  have _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E := halg
  let φ' : E →ₐ[Algebra.adjoin F (Set.range b)] M := IsAlgClosed.lift
  refine ⟨φ'.toRingHom, fun c => ?_, fun i => ?_⟩
  · have h1 : algebraMap F E c =
        algebraMap (Algebra.adjoin F (Set.range b)) E (algebraMap F _ c) := rfl
    show φ' (algebraMap F E c) = f c
    rw [h1, φ'.commutes]
    exact ψ.commutes c
  · have hmem : b i ∈ Algebra.adjoin F (Set.range b) := Algebra.subset_adjoin ⟨i, rfl⟩
    have h1 : b i = algebraMap (Algebra.adjoin F (Set.range b)) E ⟨b i, hmem⟩ := rfl
    show φ' (b i) = t i
    rw [h1, φ'.commutes]
    show ψ ⟨b i, hmem⟩ = t i
    have h2 : hb.aevalEquiv.symm ⟨b i, hmem⟩ = MvPolynomial.X i := by
      rw [AlgEquiv.symm_apply_eq, Subtype.ext_iff]
      exact ((hb.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)).symm
    show MvPolynomial.aeval t (hb.aevalEquiv.symm ⟨b i, hmem⟩) = t i
    rw [h2, MvPolynomial.aeval_X]

theorem complex_eq_lem_478 {F : Type} [Field F] [Algebra F ℂ] [Countable F] {s : Set ℂ}
    (hs : IsTranscendenceBasis F ((↑) : s → ℂ)) : Cardinal.mk s = Cardinal.mk ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem aux_lem_20466 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (algebraMap F ℂ y) = f y := by
  have _ : FaithfulSMul F ℂ :=
    (faithfulSMul_iff_algebraMap_injective F ℂ).2 (algebraMap F ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  have _ : FaithfulSMul f.fieldRange ℂ :=
    (faithfulSMul_iff_algebraMap_injective f.fieldRange ℂ).2 (algebraMap f.fieldRange ℂ).injective
  obtain ⟨s2, aux_sym_4074⟩ := exists_isTranscendenceBasis f.fieldRange ℂ
  have hc : Cardinal.mk s = Cardinal.mk s2 := (complex_eq_lem_478 hs).trans (complex_eq_lem_478 aux_sym_4074).symm
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have aux_sym_4050 : AlgebraicIndependent f.fieldRange (fun i : s => ((e i : s2) : ℂ)) :=
    aux_sym_4074.1.comp e e.injective
  have hcomp : (algebraMap f.fieldRange ℂ).comp (f.rangeRestrictFieldEquiv : F →+* f.fieldRange) = f :=
    RingHom.ext fun _ => rfl
  have ht : Function.Injective
      (MvPolynomial.eval₂Hom f (fun i : s => ((e i : s2) : ℂ))) := by
    intro p q hpq
    have aux_sym_5060 : Function.Injective
        (MvPolynomial.map (σ := s) (f.rangeRestrictFieldEquiv : F →+* f.fieldRange)) :=
      MvPolynomial.map_injective _ f.rangeRestrictFieldEquiv.injective
    apply aux_sym_5060
    apply (algebraicIndependent_iff_injective_aeval.1 aux_sym_4050)
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
    exact hpq
  obtain ⟨σ, hσ, -⟩ := aux_lem_17733 f hs.1 hs.isAlgebraic _ ht
  exact ⟨σ, hσ⟩

theorem aux_lem_182 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (f y) = algebraMap F ℂ y := by
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  obtain ⟨σ, hσ⟩ := aux_lem_20466 (F := f.fieldRange)
    ((algebraMap F ℂ).comp (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* F))
  refine ⟨σ, fun y => ?_⟩
  have h1 : f y = algebraMap f.fieldRange ℂ (f.rangeRestrictFieldEquiv y) := rfl
  rw [h1, hσ]
  simp

theorem aux_lem_29882 : aux_sym_2662.Z.auxDef_8364 := by
  intro K hK r
  have _ : FaithfulSMul K ℂ :=
    (faithfulSMul_iff_algebraMap_injective K ℂ).2 (algebraMap K ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have hc := complex_eq_lem_478 hs
  have _ : Infinite s := by
    rw [Cardinal.infinite_iff, hc, Cardinal.mk_complex]
    exact Cardinal.aleph0_le_continuum
  let e : Fin r ↪ s := Fin.valEmbedding.trans (Infinite.natEmbedding s)
  exact ⟨fun i => (e i : ℂ), hs.1.comp e e.injective⟩

theorem aux_lem_16461 : aux_sym_2662.Z.auxDef_8974 := by
  intro K L _ _ r b hb halg t ht
  have h_step_3772 : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range b)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨φ, hφ, hb'⟩ := aux_lem_17733 (algebraMap K ℂ) hb h_step_3772 t
    (fun p q h => algebraicIndependent_iff_injective_aeval.1 ht h)
  exact ⟨⟨φ, hφ⟩, hb'⟩

theorem aux_lem_23695 : aux_sym_2662.Z.auxDef_8928 := by
  intro K L hL ι
  obtain ⟨σ, hσ⟩ := aux_lem_20466 (F := L) ι.toRingHom
  obtain ⟨σ', hσ'⟩ := aux_lem_182 (F := L) ι.toRingHom
  exact ⟨σ, σ', fun y => hσ y, fun y => hσ' y⟩

theorem of_ring_hom_complex_lem_50 (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ) (h : complexDef_349 N (σ x) (σ y)) :
    complexDef_349 N x y := by
  have _ : Countable (Subfield.closure ({x, y} : Set ℂ)) := by
    have h1 := Subfield.cardinalMk_closure_le_max ({x, y} : Set ℂ)
    have h2 : Cardinal.mk ({x, y} : Set ℂ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  obtain ⟨τ, hτ⟩ := aux_lem_182 (F := Subfield.closure ({x, y} : Set ℂ))
    (σ.comp (Subfield.closure ({x, y} : Set ℂ)).subtype)
  have hx : x ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have hy : y ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have h3 := aux_sym_1422.G.aux_lem_17992 τ N (σ x) (σ y) h
  have hx' : τ (σ x) = x := hτ ⟨x, hx⟩
  have hy' : τ (σ y) = y := hτ ⟨y, hy⟩
  rwa [hx', hy'] at h3

theorem aux_lem_29435 : aux_sym_2662.Z.ringHomComplexDef_47 := by
  intro σ
  have hM : ∀ (N : ℕ) (x y : ℂ), complexDef_349 N (σ x) (σ y) ↔ complexDef_349 N x y :=
    fun N x y => ⟨of_ring_hom_complex_lem_50 σ N x y, aux_sym_1422.G.aux_lem_17992 σ N x y⟩
  refine ⟨hM, fun x => ?_⟩
  rw [aux_sym_1422.J.aux_lem_4817 (σ x), aux_sym_1422.J.aux_lem_4817 x]
  simp only [hM]

theorem le_of_intermediate_field_alg_hom_lem_2 (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    aux_sym_2662.aux_sym_332 K0 s ≤ aux_sym_2662.aux_sym_332 K0 (σ '' s) := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  unfold aux_sym_2662.aux_sym_332
  obtain ⟨I, hIs, hI, hIc⟩ :=
    Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K0 ℂ).eRk s))
  refine Matroid.le_eRk_iff.2 ⟨σ '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
  rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
  have h1 : AlgebraicIndependent K0 (fun x : I => σ (x : ℂ)) := hI.map' hinj
  exact (algebraicIndependent_image hinj.injOn).1 h1

theorem of_ring_hom_complex_lem_12 {n : ℕ} (σ : ℂ →+* ℂ) (v : Fin n → ℂ) (r : ℕ) (h : complexDef_406 v r) :
    complexDef_406 (fun i => σ (v i)) r := by
  unfold complexDef_406 aux_sym_2662.complexFinsetCardDef_6 at h ⊢
  obtain ⟨T, hT, hi⟩ := h
  refine ⟨T, hT, fun i => ?_⟩
  rcases hi i with ⟨c, hc, h_step_8070⟩ | ⟨a, ha, N, hN⟩
  · left
    refine ⟨σ c, ((aux_lem_29435 σ).2 c).2 hc, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact congrArg σ (h_step_8070 v (Set.mem_singleton v))
  · right
    refine ⟨a, ha, N, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact ((aux_lem_29435 σ).1 N _ _).2 (hN v (Set.mem_singleton v))

theorem aux_lem_14543 : aux_sym_2662.Z.intermediateFieldAlgHomComplexDef_3 := by
  intro n K0 x r w σ
  have hinj : ∀ m, Function.Injective (σ m) := fun m => (σ m).toRingHom.injective
  refine ⟨fun h => ?_, ?_⟩
  · unfold intermediateFieldComplexEventuallyDef_2 at h ⊢
    refine ⟨?_, ?_⟩
    · filter_upwards [h.1] with m hm
      refine ⟨of_ring_hom_complex_lem_12 (σ m).toRingHom (x m) r hm.1, hm.2.trans ?_⟩
      have hr : Set.range (fun i => σ m (x m i)) = σ m '' Set.range (x m) := Set.range_comp _ _
      rw [hr]
      exact le_of_intermediate_field_alg_hom_lem_2 K0 (σ m) _
    · intro N i k hik
      filter_upwards [h.2 N i k hik] with m hm
      intro h'
      exact hm (((aux_lem_29435 (σ m).toRingHom).1 N _ _).1 h')
  · ext F
    simp only [intermediateFieldMvpolyComplexDef_6, Set.mem_setOf_eq]
    apply Filter.eventually_congr
    refine Filter.Eventually.of_forall fun m => ?_
    rw [show MvPolynomial.aeval (fun i => σ m (x m i)) F = σ m (MvPolynomial.aeval (x m) F) from
      (MvPolynomial.comp_aeval_apply (x m) (σ m) F).symm]
    exact map_eq_zero_iff (σ m) (hinj m)

theorem aux_lem_31619 : aux_sym_2662.Z.aux_sym_9099 := by
  intro N x y hxy
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (aux_sym_1422.of_complex_lem_649 _ _)
  obtain ⟨q, Ψ, hΨ⟩ := aux_sym_1422.C.aux_lem_12005 N hN
  have hfin := aux_sym_1422.C.AuxNs4196.aux_lem_16053 aux_sym_1422.J.aux_lem_28575 aux_sym_1422.J.aux_lem_23684 N hN x
  have hex : ∃ j, (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j)).map (Polynomial.evalRingHom x) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply Set.infinite_univ (α := ℂ)
    apply hfin.subset
    intro z _
    show complexDef_349 N x z
    rw [hΨ]
    intro j
    rw [← Polynomial.map_evalRingHom_eval, hcon j, Polynomial.eval_zero]
  obtain ⟨j, hj⟩ := hex
  have hxK : x ∈ IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ) :=
    IntermediateField.subset_adjoin aux_sym_4014 {x} (Set.mem_singleton x)
  let φ : Polynomial aux_sym_4014 →+* IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ) :=
    Polynomial.eval₂RingHom (algebraMap aux_sym_4014 _) ⟨x, hxK⟩
  have hcomp : (algebraMap (IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ)) ℂ).comp φ =
      (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap aux_sym_4014 ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ]
    · simp [φ]
  have h_step_14558 : ((Ψ j).map φ).map (algebraMap (IntermediateField.adjoin aux_sym_4014 ({x} : Set ℂ)) ℂ) =
      (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j)).map (Polynomial.evalRingHom x) := by
    rw [Polynomial.map_map, aux_sym_1422.C.polyRingHomAlgHomDef_4, Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp]
  refine ⟨(Ψ j).map φ, fun hP => hj ?_, ?_⟩
  · rw [← h_step_14558, hP, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h_step_14558, Polynomial.map_evalRingHom_eval]
    exact (hΨ x y).1 hxy j

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs15
