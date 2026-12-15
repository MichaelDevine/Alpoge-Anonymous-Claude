import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.CoreArithmeticNs3646MvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs2750
open IntermediateField GT Set
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {q k F K K' L L' : Type} [Field q] [Field k] [Field F] [Field K] [Field K'] [Field L] [Field L']

theorem artin_galois_le_lem_1782 [Algebra F L] (α : L →+* L') (E : Subfield L') {S : Set L} (hF : ∀ c, α (algebraMap F L c) ∈ E) (hS : ∀ a ∈ S, α a ∈ E) {a : L} (h : a ∈ adjoin F S) : α a ∈ E :=
  (adjoin_le_iff.2 hS : adjoin F S ≤ (E.comap α).toIntermediateField hF) h
theorem artin_galois_prop_lem_1692 [Algebra F L] [Algebra K L'] (α : L →+* L') {S : Set L} (hF : ∀ c, IsAlgebraic K (α (algebraMap F L c))) (hS : ∀ a ∈ S, IsAlgebraic K (α a)) {a : L}
    (h : a ∈ adjoin F S) : IsAlgebraic K (α a) :=
  mem_algebraicClosure_iff.1 (artin_galois_le_lem_1782 α (algebraicClosure K L').toSubfield (fun c => mem_algebraicClosure_iff.2 (hF c)) (fun a m => mem_algebraicClosure_iff.2 (hS a m)) h)
theorem artin_galois_eq_lem_2708 [Algebra K L] [Algebra K' L'] (α : L →+* L') (hK : ∀ c, IsAlgebraic K' (α (algebraMap K L c))) {a : L} (h : IsAlgebraic K a) : IsAlgebraic K' (α a) :=
  let φ : K →+* algebraicClosure K' L' := (α.comp (algebraMap K L)).codRestrict _ fun c => mem_algebraicClosure_iff.2 (hK c)
  (h.ringHom_of_comp_eq φ α φ.injective rfl).restrictScalars K'
theorem polynomial_rings_iff_lem_504 [Algebra F L] {E : IntermediateField F L} {a : L} (h : a ∈ E) : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h⟩ : E)
theorem matrix_linear_prop_lem_2282 [Algebra F L] (E : IntermediateField F L) (T : Set E) (h : E ≤ adjoin F (Subtype.val '' T)) : adjoin F T = ⊤ :=
  top_unique fun a _ => (mem_lift a).1 ((lift_adjoin F E T).ge (h a.2))
theorem computable_abs_exists_lem (f : K →+* L) (g : F →+* L) (h : ∀ a, f a ∈ g.range) : ∃ φ : K →+* F, ∀ a, g (φ a) = f a := by
  choose φ e using h
  have i := g.injective
  exact ⟨⟨⟨⟨φ, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩, e⟩
theorem artin_galois_eq_lem_6948 [Algebra k K] [Algebra k L] {I : Type} [Fintype I] {ι : I → K →ₐ[k] L} (p : MatrixLinearDefsNs2 ι) : adjoin k (⋃ i, range (ι i)) = ⊤ :=
  top_unique (p.1.ge.trans (iSup_le fun i _ m => subset_adjoin _ _ (mem_iUnion.2 ⟨i, m⟩)))

theorem artin_galois_prop_lem_2874 [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (polynomial_rings_eq_lem_3548 : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) (top : adjoin k (⋃ i, range (ι i)) = ⊤) : MatrixLinearDefsNs2 ι := by
  have tb : IsTranscendenceBasis k fun p : I × κ => ι p.1 (y p.2) := polynomial_rings_eq_lem_3548.isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.polynomial_rings_mem_lem_68 _ top fun x m => by
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
    have (c : adjoin k (range y)) : ι i c ∈ adjoin k (range fun p : I × κ => ι p.1 (y p.2)) := artin_galois_le_lem_1782 (ι i : K →+* L) (adjoin k (range fun p : I × κ => ι p.1 (y p.2))).toSubfield
      (fun c => ((ι i).commutes c).symm ▸ IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun l => subset_adjoin k _ ⟨(i, l), rfl⟩) c.2
    exact isAlgebraic_adjoin_iff.1 (artin_galois_eq_lem_2708 (K := adjoin k (range y)) (ι i : K →+* L) (fun c => polynomial_rings_iff_lem_504 (this c)) (hy.isAlgebraic_field.isAlgebraic a)))
  refine ⟨top_unique (top.ge.trans (adjoin_le_iff.2 (iUnion_subset fun i => le_iSup (fun i => (ι i).fieldRange) i))), ?_⟩
  rw [← tb.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg]
  simp
theorem polynomial_rings_prop_of_mvpoly_poly_lem [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (polynomial_rings_eq_lem_3548 : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (v : E →ₐ[k] L) (ι' : I → K →ₐ[k] E), MatrixLinearDefsNs2 ι' ∧ ∀ i a, v (ι' i a) = ι i a := by
  let E := adjoin k (⋃ i, range (ι i))
  let ι' : I → K →ₐ[k] E := fun i => ⟨(ι i : K →+* L).codRestrict E fun a => subset_adjoin _ _ (mem_iUnion.2 ⟨i, a, rfl⟩), fun c => Subtype.ext ((ι i).commutes c)⟩
  exact ⟨E, inferInstance, inferInstance, E.val, ι', artin_galois_prop_lem_2874 ι' hy (AlgebraicIndependent.of_comp E.val polynomial_rings_eq_lem_3548)
    (matrix_linear_prop_lem_2282 E _ (adjoin.mono _ _ _ (iUnion_subset fun i => range_subset_iff.2 fun a => ⟨ι' i a, mem_iUnion.2 ⟨i, a, rfl⟩, rfl⟩))), fun _ _ => rfl⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
theorem artin_galois_eq_lem_8952 (j : K →ₐ[k] L) (f : ArtinGaloisNs k K) (h : adjoin F (range j) = ⊤) : ArtinGaloisNs F L := by
  classical
  obtain ⟨S, hS⟩ := f
  refine ⟨S.image j, top_unique (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => artin_galois_le_lem_1782 (j : K →+* L) (adjoin F (S.image j : Set L)).toSubfield (fun c => ?_)
    (fun a m => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem j m))) (hS.ge mem_top))))⟩
  exact ((j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)).symm ▸ IntermediateField.algebraMap_mem _ _
theorem artin_galois_eq_lem_7252 [Algebra.IsAlgebraic k F] (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) : WittSubspaceNs64 F j := ⟨h, by
  obtain ⟨σ, z, hz⟩ := exists_isTranscendenceBasis' k K
  exact (((hz.1.map' j.toRingHom.injective).extendScalars F).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j hz h)).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg⟩
theorem artin_galois_eq_lem_5990 {σ : Type} [Finite σ] {j : K →ₐ[k] L} (h : WittSubspaceNs64 F j) {z : σ → K} (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) :=
  (CoreArithmeticNs3646.polynomial_rings_prop_lem_1586 j hz h.1 h.2).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j hz h.1)
variable [CharZero k]
theorem matrix_linear_eq_lem_9180 (sub : IsMatrixLinearEqPred912) (j : K →ₐ[k] L) (g : GeneralType k K) (h : adjoin F (range j) = ⊤) : GeneralType F L :=
  sub k F L K j g (artin_galois_eq_lem_8952 j g.1 h) ⟨fun _ => polynomial_rings_iff_lem_504 (h.ge mem_top)⟩
theorem finrank_det_le_of_submodule_matrix_lem (sub : IsMatrixLinearEqPred912) (j : K →ₐ[k] L) (g : GeneralType k K) : GeneralType F (adjoin F (range j)) :=
  let j' : K →ₐ[k] adjoin F (range j) := ⟨(j : K →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, rfl⟩, fun c => Subtype.ext (j.commutes c)⟩
  matrix_linear_eq_lem_9180 sub j' g (matrix_linear_prop_lem_2282 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j' a, ⟨a, rfl⟩, rfl⟩)))

theorem polynomial_rings_eq_lem_2960 (down : MatrixLinearNs2428) (galois_mem_lem_4 : CoreArithmeticNs4000) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (k₀ : Type) [Field k₀] [Algebra k k₀] [Algebra k₀ K] [IsScalarTower k k₀ K] [Algebra.IsAlgebraic k k₀]
    (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k₀ K) (f : ArtinGaloisNs k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : GeneralType F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), GeneralType k C ∧ W ≤ adjoin F (range fun a => j (c a)) := by
  obtain ⟨φ, hφ⟩ := computable_abs_exists_lem ((j : K →+* L).comp (algebraMap k₀ K)) (algebraMap F L) fun a => minpoly.mem_range_of_degree_eq_one F _ (IsAlgClosed.degree_eq_one_of_irreducible F
    (minpoly.irreducible ((((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := K)).algHom j).tower_top F).isIntegral))
  let _ : Algebra k₀ F := φ.toAlgebra
  let _ : Algebra k₀ L := ((j : K →+* L).comp (algebraMap k₀ K)).toAlgebra
  have : IsScalarTower k₀ F L := .of_algebraMap_eq fun c => (hφ c).symm
  have : IsScalarTower k k₀ F := .of_algebraMap_eq fun c => (algebraMap F L).injective ((IsScalarTower.algebraMap_apply k F L c).symm.trans
    (((j.commutes c).symm.trans (congrArg j (IsScalarTower.algebraMap_apply k k₀ K c))).trans (hφ _).symm))
  have : Algebra.IsAlgebraic k₀ F := Algebra.IsAlgebraic.tower_top (K := k) k₀
  have := submoduleDef_248 k k₀
  let j' : K →ₐ[k₀] L := ⟨j, fun _ => rfl⟩
  obtain ⟨C, polynomialRingsDef_228, le⟩ := galois_mem_lem_4 k₀ F L K j' ‹_› (f.top k₀) polynomial_rings_eq_lem_2166 (artin_galois_eq_lem_7252 j' h) W g
  obtain ⟨S, hS⟩ := polynomialRingsDef_228.1
  let C₀ := adjoin k (S : Set C)
  refine ⟨C₀, inferInstance, inferInstance, (C.val.restrictScalars k).comp C₀.val, down k k₀ C C₀ C₀.val (fg_top_iff.2 (essFiniteType_iff.2 ⟨S, rfl⟩))
    (artin_galois_eq_lem_7252 _ (top_unique (hS.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin k _ m⟩, rfl⟩)))) polynomialRingsDef_228, le.trans (adjoin_le_iff.2 ?_)⟩
  rintro _ ⟨a, m, rfl⟩
  exact artin_galois_le_lem_1782 ((j : K →+* L).comp (algebraMap C K)) (adjoin F (range fun a => j (((C.val.restrictScalars k).comp C₀.val) a))).toSubfield
    (fun c => hφ c ▸ IntermediateField.algebraMap_mem _ (φ c)) (fun b n => subset_adjoin _ _ ⟨⟨b, subset_adjoin k _ n⟩, rfl⟩) (hS.ge mem_top : (⟨a, m⟩ : C) ∈ _)
theorem ArtinGaloisStruct494 (down : MatrixLinearNs2428) (galois_mem_lem_4 : CoreArithmeticNs4000) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (f : ArtinGaloisNs k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : GeneralType F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), GeneralType k C ∧ W ≤ adjoin F (range fun a => j (c a)) :=
  polynomial_rings_eq_lem_2960 down galois_mem_lem_4 (algebraicClosure k K) (fun a al => mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 (al.restrictScalars k)⟩, rfl⟩) f j h W g
end

variable (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (sub : IsMatrixLinearEqPred912) (down : MatrixLinearNs2428) (sum_iff_lem_44 : MatrixLinearStruct144) (pow : ArtinGaloisStruct596) (galois_mem_lem_4 : CoreArithmeticNs4000) (sum_le_lem_864 : IsMatrixLinearExistsPred568) {q Ω R : Type} [Field q] [Field Ω] [Field R] [CharZero q] [Algebra q ArtinGaloisStruct462] [Algebra.IsAlgebraic q ArtinGaloisStruct462]
include matrixLinearDef_1116 sub down sum_iff_lem_44 pow galois_mem_lem_4 sum_le_lem_864
theorem ArtinGaloisStruct12 [Algebra q Ω] [Algebra Ω R] (f : ArtinGaloisNs q Ω) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) (g : GeneralType Ω R) : ∃ n > 0, ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), MatrixLinearDefsNs2 ι ∧
    ∃ (C : Type) (_ : Field C) (_ : Algebra q C) (c : C →+* L), (∀ x, c (algebraMap q C x) = algebraMap Ω L (algebraMap q Ω x)) ∧ GeneralType q C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a := by
  classical
  have := submoduleDef_248 q Ω
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := sum_iff_lem_44.2 q Ω f ArtinGaloisStruct462
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := submoduleDef_248 q Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := sum_iff_lem_44.2 Ω R g.1 Ω'
  let _ : Algebra ArtinGaloisStruct462 R' := ((algebraMap Ω' R').comp (algebraMap ArtinGaloisStruct462 Ω')).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 Ω' R' := .of_algebraMap_eq fun _ => rfl
  have h_step_hyp_28236 : ArtinGaloisNs ArtinGaloisStruct462 Ω' := artin_galois_eq_lem_8952 j₀ f f₀.1
  have artinGaloisDef_1580 : ArtinGaloisNs Ω' R' := artin_galois_eq_lem_8952 j₁ g.1 f₁.1
  have h_eq_hyp_5642 := (sum_iff_lem_44.1 Ω Ω' R' R j₁ g.1 polynomial_rings_eq_lem_2166 f₁).1
  obtain ⟨τ, _, t, ht⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 h_step_hyp_28236
  obtain ⟨κ, _, y, hy⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 g.1
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  have hy' := artin_galois_eq_lem_5990 f₁ hy
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 Ω' R' artinGaloisDef_1580 κ _ hy').1
  obtain ⟨n, n0, hn⟩ := sum_le_lem_864 Ω' R' τ κ t _ D h_step_hyp_28236 ht hD h_eq_hyp_5642 (matrix_linear_eq_lem_9180 sub j₁ g f₁.1)
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' artinGaloisDef_1580 (Fin n)
  let _ : Algebra ArtinGaloisStruct462 L' := ((algebraMap Ω' L').comp (algebraMap ArtinGaloisStruct462 Ω')).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L' := ((algebraMap Ω' L').comp (algebraMap q Ω')).toAlgebra
  have : IsScalarTower q ArtinGaloisStruct462 L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply q ArtinGaloisStruct462 Ω' c)
  have : IsScalarTower q Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, IsConvexMeasureExistsPred54, convexMeasureDef_756⟩ := hn L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := polynomial_rings_prop_of_mvpoly_poly_lem (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' artinGaloisDef_1580 h_eq_hyp_5642 L' _ ι' p').2.2.2.1 κ _ hy').1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra q L := ((algebraMap Ω L).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin ArtinGaloisStruct462 (range (v.restrictScalars q)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin ArtinGaloisStruct462 (range (v.restrictScalars q)) := artin_galois_le_lem_1782 (algebraMap Ω' L') (adjoin ArtinGaloisStruct462 (range (v.restrictScalars q))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => artin_galois_le_lem_1782 (RingHom.id _) (adjoin ArtinGaloisStruct462 (range (v.restrictScalars q))).toSubfield m1 (fun b m => ?_) ((artin_galois_eq_lem_6948 p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact artin_galois_le_lem_1782 (ι' i : R' →+* L') (adjoin ArtinGaloisStruct462 (range (v.restrictScalars q))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin ArtinGaloisStruct462 (range (v.restrictScalars q)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, polynomialRingsDef_228, le⟩ := ArtinGaloisStruct494 down galois_mem_lem_4 (f.trans (pow.2 Ω R g.1 polynomial_rings_eq_lem_2166 L _ ι p).1) (v.restrictScalars q) top W IsConvexMeasureExistsPred54
  refine ⟨n, n0, L, _, _, ι, p, C, _, _, c, c.commutes, polynomialRingsDef_228, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (polynomial_rings_iff_lem_504 h).algebraMap
  have h_step_hyp_61992 (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : ArtinGaloisStruct462) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap ArtinGaloisStruct462 L' x) := artin_galois_eq_lem_2708 (algebraMap ArtinGaloisStruct462 L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply q ArtinGaloisStruct462 L', IsScalarTower.algebraMap_apply q Ω L']
    exact h_step_hyp_61992 _) (Algebra.IsAlgebraic.isAlgebraic (R := q) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (artin_galois_eq_lem_2708 (RingHom.id L') (fun d => artin_galois_prop_lem_1692 (RingHom.id _)
    (fun x => artin_galois_prop_lem_1692 (algebraMap Ω' L') hq (forall_mem_range.2 h_step_hyp_61992) (f₀.1.ge mem_top))
    (fun w n => artin_galois_prop_lem_1692 (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (convexMeasureDef_756.isAlgebraic _))

theorem fin (cmp : IsMatrixLinearEqPred1446) {k Ω₀ R₀ : Type} [Field k] [Field Ω₀] [Field R₀] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra k Ω] [Algebra Ω R] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : WittSubspaceNs64 Ω j) (f : ArtinGaloisNs q Ω₀) (f₀ : ArtinGaloisNs Ω₀ R₀) (h_step_hyp_46284 : CoreArithmeticNs184 Ω₀ R₀)
    (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) (g : GeneralType Ω R) : ∃ n₀, ∀ n ≥ n₀, IsMatrixLinearPropPred30 k Ω R (Fin n) fun L _ _ _ _ _ =>
      ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  have := submoduleDef_248 q k
  have := submoduleDef_248 q Ω₀
  have := submoduleDef_248 k Ω
  obtain ⟨n, n0, L₀, _, _, ι₀, p₀, C, _, _, c, hc, polynomialRingsDef_228, al⟩ := ArtinGaloisStruct12 matrixLinearDef_1116 sub down sum_iff_lem_44 pow galois_mem_lem_4 sum_le_lem_864 f h_step_hyp_46284 (down Ω₀ Ω R R₀ j f₀ fr g)
  refine ⟨n, fun n' le L _ _ _ _ ι p => ?_⟩
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := polynomial_rings_prop_of_mvpoly_poly_lem (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R g.1 polynomial_rings_eq_lem_2166 L _ ι p).2.2.2.1 κ _ (artin_galois_eq_lem_5990 fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ h_step_hyp_46284 L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := polynomial_rings_iff_lem_504 (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => finrank_det_le_of_submodule_matrix_lem sub (β e) polynomialRingsDef_228, ⟨fun a => artin_galois_prop_lem_1692 (RingHom.id L) h1 (fun b m => ?_) ((artin_galois_eq_lem_6948 p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine artin_galois_prop_lem_1692 (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    artin_galois_eq_lem_2708 ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => artin_galois_prop_lem_1692 (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => polynomial_rings_iff_lem_504 (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end UniformBounds.ArtinGaloisNs2750
