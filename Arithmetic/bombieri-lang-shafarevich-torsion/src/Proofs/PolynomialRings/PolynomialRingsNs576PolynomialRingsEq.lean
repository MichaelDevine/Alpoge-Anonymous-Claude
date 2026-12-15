import Mathlib
import Proofs.ArtinGalois.ZHyp
import Proofs.CoreArithmetic.CCoreArithmeticEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs60AbelianHeightsEq
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.ArtinGalois.CMatrixInjEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs576

open PolynomialRingsNs360 (IsPolynomialRingsExistsPred266 IsCM AlgebraicNumbers)

noncomputable section

theorem polynomial_rings_eq_of_mvpoly_poly_lem_734 {F E M ι : Type} [Field F] [Field E] [Field M] [IsAlgClosed M]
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

theorem polynomial_rings_eq_lem_4664 {F : Type} [Field F] [Algebra F ℂ] [Countable F] {s : Set ℂ}
    (hs : IsTranscendenceBasis F ((↑) : s → ℂ)) : Cardinal.mk s = Cardinal.mk ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem polynomial_rings_exists_lem_518 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (algebraMap F ℂ y) = f y := by
  have _ : FaithfulSMul F ℂ :=
    (faithfulSMul_iff_algebraMap_injective F ℂ).2 (algebraMap F ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  have _ : FaithfulSMul f.fieldRange ℂ :=
    (faithfulSMul_iff_algebraMap_injective f.fieldRange ℂ).2 (algebraMap f.fieldRange ℂ).injective
  obtain ⟨s2, det_eq_lem_132⟩ := exists_isTranscendenceBasis f.fieldRange ℂ
  have hc : Cardinal.mk s = Cardinal.mk s2 := (polynomial_rings_eq_lem_4664 hs).trans (polynomial_rings_eq_lem_4664 det_eq_lem_132).symm
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have polynomial_rings_eq_lem_2624 : AlgebraicIndependent f.fieldRange (fun i : s => ((e i : s2) : ℂ)) :=
    det_eq_lem_132.1.comp e e.injective
  have hcomp : (algebraMap f.fieldRange ℂ).comp (f.rangeRestrictFieldEquiv : F →+* f.fieldRange) = f :=
    RingHom.ext fun _ => rfl
  have ht : Function.Injective
      (MvPolynomial.eval₂Hom f (fun i : s => ((e i : s2) : ℂ))) := by
    intro p q hpq
    have mvpoly_poly_coeff_eq_lem_106 : Function.Injective
        (MvPolynomial.map (σ := s) (f.rangeRestrictFieldEquiv : F →+* f.fieldRange)) :=
      MvPolynomial.map_injective _ f.rangeRestrictFieldEquiv.injective
    apply mvpoly_poly_coeff_eq_lem_106
    apply (algebraicIndependent_iff_injective_aeval.1 polynomial_rings_eq_lem_2624)
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
    exact hpq
  obtain ⟨σ, hσ, -⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_734 f hs.1 hs.isAlgebraic _ ht
  exact ⟨σ, hσ⟩

theorem matrix_eq_lem_16 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (f y) = algebraMap F ℂ y := by
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  obtain ⟨σ, hσ⟩ := polynomial_rings_exists_lem_518 (F := f.fieldRange)
    ((algebraMap F ℂ).comp (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* F))
  refine ⟨σ, fun y => ?_⟩
  have h1 : f y = algebraMap f.fieldRange ℂ (f.rangeRestrictFieldEquiv y) := rfl
  rw [h1, hσ]
  simp

theorem polynomial_rings_eq_lem_6650 : TensorLiouvilleNs66.Z.IsArtinGaloisExistsPred314 := by
  intro K hK r
  have _ : FaithfulSMul K ℂ :=
    (faithfulSMul_iff_algebraMap_injective K ℂ).2 (algebraMap K ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have hc := polynomial_rings_eq_lem_4664 hs
  have _ : Infinite s := by
    rw [Cardinal.infinite_iff, hc, Cardinal.mk_complex]
    exact Cardinal.aleph0_le_continuum
  let e : Fin r ↪ s := Fin.valEmbedding.trans (Infinite.natEmbedding s)
  exact ⟨fun i => (e i : ℂ), hs.1.comp e e.injective⟩

theorem polynomial_rings_eq_lem_3688 : TensorLiouvilleNs66.Z.IsArtinGaloisExistsPred344 := by
  intro K L _ _ r b hb halg t ht
  have h_step_hyp_4280 : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range b)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨φ, hφ, hb'⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_734 (algebraMap K ℂ) hb h_step_hyp_4280 t
    (fun p q h => algebraicIndependent_iff_injective_aeval.1 ht h)
  exact ⟨⟨φ, hφ⟩, hb'⟩

theorem polynomial_rings_eq_lem_5288 : TensorLiouvilleNs66.Z.IsArtinGaloisExistsPred342 := by
  intro K L hL ι
  obtain ⟨σ, hσ⟩ := polynomial_rings_exists_lem_518 (F := L) ι.toRingHom
  obtain ⟨σ', hσ'⟩ := matrix_eq_lem_16 (F := L) ι.toRingHom
  exact ⟨σ, σ', fun y => hσ y, fun y => hσ' y⟩

theorem polynomial_rings_prop_lem_1308 (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ) (h : IsPolynomialRingsExistsPred266 N (σ x) (σ y)) :
    IsPolynomialRingsExistsPred266 N x y := by
  have _ : Countable (Subfield.closure ({x, y} : Set ℂ)) := by
    have h1 := Subfield.cardinalMk_closure_le_max ({x, y} : Set ℂ)
    have h2 : Cardinal.mk ({x, y} : Set ℂ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  obtain ⟨τ, hτ⟩ := matrix_eq_lem_16 (F := Subfield.closure ({x, y} : Set ℂ))
    (σ.comp (Subfield.closure ({x, y} : Set ℂ)).subtype)
  have hx : x ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have hy : y ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have h3 := PolynomialRingsNs360.G.card_eq_lem_362 τ N (σ x) (σ y) h
  have hx' : τ (σ x) = x := hτ ⟨x, hx⟩
  have hy' : τ (σ y) = y := hτ ⟨y, hy⟩
  rwa [hx', hy'] at h3

theorem polynomial_rings_iff_lem_502 : TensorLiouvilleNs66.Z.IsArtinGaloisIffPred106 := by
  intro σ
  have hM : ∀ (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N (σ x) (σ y) ↔ IsPolynomialRingsExistsPred266 N x y :=
    fun N x y => ⟨polynomial_rings_prop_lem_1308 σ N x y, PolynomialRingsNs360.G.card_eq_lem_362 σ N x y⟩
  refine ⟨hM, fun x => ?_⟩
  rw [PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 (σ x), PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 x]
  simp only [hM]

theorem polynomial_rings_le_lem_612 (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    TensorLiouvilleNs66.artinGaloisDef_56 K0 s ≤ TensorLiouvilleNs66.artinGaloisDef_56 K0 (σ '' s) := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  unfold TensorLiouvilleNs66.artinGaloisDef_56
  obtain ⟨I, hIs, hI, hIc⟩ :=
    Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K0 ℂ).eRk s))
  refine Matroid.le_eRk_iff.2 ⟨σ '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
  rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
  have h1 : AlgebraicIndependent K0 (fun x : I => σ (x : ℂ)) := hI.map' hinj
  exact (algebraicIndependent_image hinj.injOn).1 h1

theorem polynomial_rings_eq_lem_1538 {n : ℕ} (σ : ℂ →+* ℂ) (v : Fin n → ℂ) (r : ℕ) (h : IsArtinGaloisEqPred1350 v r) :
    IsArtinGaloisEqPred1350 (fun i => σ (v i)) r := by
  unfold IsArtinGaloisEqPred1350 TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 at h ⊢
  obtain ⟨T, hT, hi⟩ := h
  refine ⟨T, hT, fun i => ?_⟩
  rcases hi i with ⟨c, hc, h_exp_le_hyp_16⟩ | ⟨a, ha, N, hN⟩
  · left
    refine ⟨σ c, ((polynomial_rings_iff_lem_502 σ).2 c).2 hc, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact congrArg σ (h_exp_le_hyp_16 v (Set.mem_singleton v))
  · right
    refine ⟨a, ha, N, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact ((polynomial_rings_iff_lem_502 σ).1 N _ _).2 (hN v (Set.mem_singleton v))

theorem inj_eq_lem_252 : TensorLiouvilleNs66.Z.IsArtinGaloisEqPred1812 := by
  intro n K0 x r w σ
  have hinj : ∀ m, Function.Injective (σ m) := fun m => (σ m).toRingHom.injective
  refine ⟨fun h => ?_, ?_⟩
  · unfold IsArtinGaloisEventuallyPred24 at h ⊢
    refine ⟨?_, ?_⟩
    · filter_upwards [h.1] with m hm
      refine ⟨polynomial_rings_eq_lem_1538 (σ m).toRingHom (x m) r hm.1, hm.2.trans ?_⟩
      have hr : Set.range (fun i => σ m (x m i)) = σ m '' Set.range (x m) := Set.range_comp _ _
      rw [hr]
      exact polynomial_rings_le_lem_612 K0 (σ m) _
    · intro N i k hik
      filter_upwards [h.2 N i k hik] with m hm
      intro h'
      exact hm (((polynomial_rings_iff_lem_502 (σ m).toRingHom).1 N _ _).1 h')
  · ext F
    simp only [mvpolyPolyDef_840, Set.mem_setOf_eq]
    apply Filter.eventually_congr
    refine Filter.Eventually.of_forall fun m => ?_
    rw [show MvPolynomial.aeval (fun i => σ m (x m i)) F = σ m (MvPolynomial.aeval (x m) F) from
      (MvPolynomial.comp_aeval_apply (x m) (σ m) F).symm]
    exact map_eq_zero_iff (σ m) (hinj m)

theorem abs_eq_lem_1466 : TensorLiouvilleNs66.Z.MatrixLinearNs2380 := by
  intro N x y hxy
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (PolynomialRingsNs360.polynomial_rings_eq_lem_5200 _ _)
  obtain ⟨q, Ψ, hΨ⟩ := PolynomialRingsNs360.C.core_arithmetic_eq_lem_9286 N hN
  have hfin := PolynomialRingsNs360.C.AbelianHeightsNs342.abs_eq_lem_744 PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 PolynomialRingsNs360.J.matrix_linear_eq_lem_9994 N hN x
  have hex : ∃ j, (PolynomialRingsNs360.C.polyDef_30 AlgebraicNumbers (Ψ j)).map (Polynomial.evalRingHom x) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply Set.infinite_univ (α := ℂ)
    apply hfin.subset
    intro z _
    show IsPolynomialRingsExistsPred266 N x z
    rw [hΨ]
    intro j
    rw [← Polynomial.map_evalRingHom_eval, hcon j, Polynomial.eval_zero]
  obtain ⟨j, hj⟩ := hex
  have hxK : x ∈ IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ) :=
    IntermediateField.subset_adjoin AlgebraicNumbers {x} (Set.mem_singleton x)
  let φ : Polynomial AlgebraicNumbers →+* IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ) :=
    Polynomial.eval₂RingHom (algebraMap AlgebraicNumbers _) ⟨x, hxK⟩
  have hcomp : (algebraMap (IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ)) ℂ).comp φ =
      (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap AlgebraicNumbers ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ]
    · simp [φ]
  have h_step_hyp_16526 : ((Ψ j).map φ).map (algebraMap (IntermediateField.adjoin AlgebraicNumbers ({x} : Set ℂ)) ℂ) =
      (PolynomialRingsNs360.C.polyDef_30 AlgebraicNumbers (Ψ j)).map (Polynomial.evalRingHom x) := by
    rw [Polynomial.map_map, PolynomialRingsNs360.C.polyDef_30, Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp]
  refine ⟨(Ψ j).map φ, fun hP => hj ?_, ?_⟩
  · rw [← h_step_hyp_16526, hP, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h_step_hyp_16526, Polynomial.map_evalRingHom_eval]
    exact (hΨ x y).1 hxy j

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs576
