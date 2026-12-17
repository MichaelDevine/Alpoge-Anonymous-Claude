import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs5970
open IntermediateField GT Set
open AuxNs5946 (aux_sym_7787)
section
variable {q k F K K' L L' : Type} [Field q] [Field k] [Field F] [Field K] [Field K'] [Field L] [Field L']

theorem aux_lem_16176 [Algebra F L] (α : L →+* L') (E : Subfield L') {S : Set L} (hF : ∀ c, α (algebraMap F L c) ∈ E) (hS : ∀ a ∈ S, α a ∈ E) {a : L} (h : a ∈ adjoin F S) : α a ∈ E :=
  (adjoin_le_iff.2 hS : adjoin F S ≤ (E.comap α).toIntermediateField hF) h
theorem aux_lem_17419 [Algebra F L] [Algebra K L'] (α : L →+* L') {S : Set L} (hF : ∀ c, IsAlgebraic K (α (algebraMap F L c))) (hS : ∀ a ∈ S, IsAlgebraic K (α a)) {a : L}
    (h : a ∈ adjoin F S) : IsAlgebraic K (α a) :=
  mem_algebraicClosure_iff.1 (aux_lem_16176 α (algebraicClosure K L').toSubfield (fun c => mem_algebraicClosure_iff.2 (hF c)) (fun a m => mem_algebraicClosure_iff.2 (hS a m)) h)
theorem of_ring_hom_alg_hom_lem_13 [Algebra K L] [Algebra K' L'] (α : L →+* L') (hK : ∀ c, IsAlgebraic K' (α (algebraMap K L c))) {a : L} (h : IsAlgebraic K a) : IsAlgebraic K' (α a) :=
  let φ : K →+* algebraicClosure K' L' := (α.comp (algebraMap K L)).codRestrict _ fun c => mem_algebraicClosure_iff.2 (hK c)
  (h.ringHom_of_comp_eq φ α φ.injective rfl).restrictScalars K'
theorem aux_lem_29707 [Algebra F L] {E : IntermediateField F L} {a : L} (h : a ∈ E) : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h⟩ : E)
theorem aux_lem_29753 [Algebra F L] (E : IntermediateField F L) (T : Set E) (h : E ≤ adjoin F (Subtype.val '' T)) : adjoin F T = ⊤ :=
  top_unique fun a _ => (mem_lift a).1 ((lift_adjoin F E T).ge (h a.2))
theorem aux_sym_111 (f : K →+* L) (g : F →+* L) (h : ∀ a, f a ∈ g.range) : ∃ φ : K →+* F, ∀ a, g (φ a) = f a := by
  choose φ e using h
  have i := g.injective
  exact ⟨⟨⟨⟨φ, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩, e⟩
theorem i_union_eq_of_alg_hom_lem_2 [Algebra k K] [Algebra k L] {I : Type} [Fintype I] {ι : I → K →ₐ[k] L} (p : AuxNs216 ι) : adjoin k (⋃ i, range (ι i)) = ⊤ :=
  top_unique (p.1.ge.trans (iSup_le fun i _ m => subset_adjoin _ _ (mem_iUnion.2 ⟨i, m⟩)))

theorem aux_lem_30818 [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (aux_sym_5436 : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) (top : adjoin k (⋃ i, range (ι i)) = ⊤) : AuxNs216 ι := by
  have tb : IsTranscendenceBasis k fun p : I × κ => ι p.1 (y p.2) := aux_sym_5436.isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_1285 _ top fun x m => by
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
    have (c : adjoin k (range y)) : ι i c ∈ adjoin k (range fun p : I × κ => ι p.1 (y p.2)) := aux_lem_16176 (ι i : K →+* L) (adjoin k (range fun p : I × κ => ι p.1 (y p.2))).toSubfield
      (fun c => ((ι i).commutes c).symm ▸ IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun l => subset_adjoin k _ ⟨(i, l), rfl⟩) c.2
    exact isAlgebraic_adjoin_iff.1 (of_ring_hom_alg_hom_lem_13 (K := adjoin k (range y)) (ι i : K →+* L) (fun c => aux_lem_29707 (this c)) (hy.isAlgebraic_field.isAlgebraic a)))
  refine ⟨top_unique (top.ge.trans (adjoin_le_iff.2 (iUnion_subset fun i => le_iSup (fun i => (ι i).fieldRange) i))), ?_⟩
  rw [← tb.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg]
  simp
theorem aux_lem_199 [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (aux_sym_5436 : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (v : E →ₐ[k] L) (ι' : I → K →ₐ[k] E), AuxNs216 ι' ∧ ∀ i a, v (ι' i a) = ι i a := by
  let E := adjoin k (⋃ i, range (ι i))
  let ι' : I → K →ₐ[k] E := fun i => ⟨(ι i : K →+* L).codRestrict E fun a => subset_adjoin _ _ (mem_iUnion.2 ⟨i, a, rfl⟩), fun c => Subtype.ext ((ι i).commutes c)⟩
  exact ⟨E, inferInstance, inferInstance, E.val, ι', aux_lem_30818 ι' hy (AlgebraicIndependent.of_comp E.val aux_sym_5436)
    (aux_lem_29753 E _ (adjoin.mono _ _ _ (iUnion_subset fun i => range_subset_iff.2 fun a => ⟨ι' i a, mem_iUnion.2 ⟨i, a, rfl⟩, rfl⟩))), fun _ _ => rfl⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
theorem aux_lem_28220 (j : K →ₐ[k] L) (f : AuxNs15 k K) (h : adjoin F (range j) = ⊤) : AuxNs15 F L := by
  classical
  obtain ⟨S, hS⟩ := f
  refine ⟨S.image j, top_unique (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => aux_lem_16176 (j : K →+* L) (adjoin F (S.image j : Set L)).toSubfield (fun c => ?_)
    (fun a m => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem j m))) (hS.ge mem_top))))⟩
  exact ((j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)).symm ▸ IntermediateField.algebraMap_mem _ _
theorem of_alg_hom_lem_157 [Algebra.IsAlgebraic k F] (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) : aux_sym_311 F j := ⟨h, by
  obtain ⟨σ, z, hz⟩ := exists_isTranscendenceBasis' k K
  exact (((hz.1.map' j.toRingHom.injective).extendScalars F).isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_299 j hz h)).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg⟩
theorem of_alg_hom_lem_135 {σ : Type} [Finite σ] {j : K →ₐ[k] L} (h : aux_sym_311 F j) {z : σ → K} (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) :=
  (AuxNs6253.aux_lem_26172 j hz h.1 h.2).isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_299 j hz h.1)
variable [CharZero k]
theorem aux_decl_809 (sub : auxDef_6731) (j : K →ₐ[k] L) (g : auxDef_13048 k K) (h : adjoin F (range j) = ⊤) : auxDef_13048 F L :=
  sub k F L K j g (aux_lem_28220 j g.1 h) ⟨fun _ => aux_lem_29707 (h.ge mem_top)⟩
theorem aux_sym_5283 (sub : auxDef_6731) (j : K →ₐ[k] L) (g : auxDef_13048 k K) : auxDef_13048 F (adjoin F (range j)) :=
  let j' : K →ₐ[k] adjoin F (range j) := ⟨(j : K →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, rfl⟩, fun c => Subtype.ext (j.commutes c)⟩
  aux_decl_809 sub j' g (aux_lem_29753 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j' a, ⟨a, rfl⟩, rfl⟩)))

theorem aux_sym_4574 (down : AuxNs5791) (aux_sym_7594 : AuxNs6879) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (k₀ : Type) [Field k₀] [Algebra k k₀] [Algebra k₀ K] [IsScalarTower k k₀ K] [Algebra.IsAlgebraic k k₀]
    (aux_sym_3431 : AuxNs360 k₀ K) (f : AuxNs15 k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : auxDef_13048 F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), auxDef_13048 k C ∧ W ≤ adjoin F (range fun a => j (c a)) := by
  obtain ⟨φ, hφ⟩ := aux_sym_111 ((j : K →+* L).comp (algebraMap k₀ K)) (algebraMap F L) fun a => minpoly.mem_range_of_degree_eq_one F _ (IsAlgClosed.degree_eq_one_of_irreducible F
    (minpoly.irreducible ((((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := K)).algHom j).tower_top F).isIntegral))
  let _ : Algebra k₀ F := φ.toAlgebra
  let _ : Algebra k₀ L := ((j : K →+* L).comp (algebraMap k₀ K)).toAlgebra
  have : IsScalarTower k₀ F L := .of_algebraMap_eq fun c => (hφ c).symm
  have : IsScalarTower k k₀ F := .of_algebraMap_eq fun c => (algebraMap F L).injective ((IsScalarTower.algebraMap_apply k F L c).symm.trans
    (((j.commutes c).symm.trans (congrArg j (IsScalarTower.algebraMap_apply k k₀ K c))).trans (hφ _).symm))
  have : Algebra.IsAlgebraic k₀ F := Algebra.IsAlgebraic.tower_top (K := k) k₀
  have := aux_sym_7755 k k₀
  let j' : K →ₐ[k₀] L := ⟨j, fun _ => rfl⟩
  obtain ⟨C, aux_sym_2037, le⟩ := aux_sym_7594 k₀ F L K j' ‹_› (f.top k₀) aux_sym_3431 (of_alg_hom_lem_157 j' h) W g
  obtain ⟨S, hS⟩ := aux_sym_2037.1
  let C₀ := adjoin k (S : Set C)
  refine ⟨C₀, inferInstance, inferInstance, (C.val.restrictScalars k).comp C₀.val, down k k₀ C C₀ C₀.val (fg_top_iff.2 (essFiniteType_iff.2 ⟨S, rfl⟩))
    (of_alg_hom_lem_157 _ (top_unique (hS.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin k _ m⟩, rfl⟩)))) aux_sym_2037, le.trans (adjoin_le_iff.2 ?_)⟩
  rintro _ ⟨a, m, rfl⟩
  exact aux_lem_16176 ((j : K →+* L).comp (algebraMap C K)) (adjoin F (range fun a => j (((C.val.restrictScalars k).comp C₀.val) a))).toSubfield
    (fun c => hφ c ▸ IntermediateField.algebraMap_mem _ (φ c)) (fun b n => subset_adjoin _ _ ⟨⟨b, subset_adjoin k _ n⟩, rfl⟩) (hS.ge mem_top : (⟨a, m⟩ : C) ∈ _)
theorem alg_hom_le_of_intermediate_field_lem_2 (down : AuxNs5791) (aux_sym_7594 : AuxNs6879) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (f : AuxNs15 k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : auxDef_13048 F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), auxDef_13048 k C ∧ W ≤ adjoin F (range fun a => j (c a)) :=
  aux_sym_4574 down aux_sym_7594 (algebraicClosure k K) (fun a al => mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 (al.restrictScalars k)⟩, rfl⟩) f j h W g
end

variable (aux_sym_7649 : auxDef_12162) (sub : auxDef_6731) (down : AuxNs5791) (aux_sym_4751 : auxDef_5391) (pow : auxDef_12860) (aux_sym_7594 : AuxNs6879) (aux_sym_6313 : intermediateFieldDef_72) {q Ω R : Type} [Field q] [Field Ω] [Field R] [CharZero q] [Algebra q aux_sym_7787] [Algebra.IsAlgebraic q aux_sym_7787]
include aux_sym_7649 sub down aux_sym_4751 pow aux_sym_7594 aux_sym_6313
theorem aux_sym_363 [Algebra q Ω] [Algebra Ω R] (f : AuxNs15 q Ω) (aux_sym_3431 : AuxNs360 Ω R) (g : auxDef_13048 Ω R) : ∃ n > 0, ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), AuxNs216 ι ∧
    ∃ (C : Type) (_ : Field C) (_ : Algebra q C) (c : C →+* L), (∀ x, c (algebraMap q C x) = algebraMap Ω L (algebraMap q Ω x)) ∧ auxDef_13048 q C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a := by
  classical
  have := aux_sym_7755 q Ω
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := aux_sym_4751.2 q Ω f aux_sym_7787
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := aux_sym_7755 q Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := aux_sym_4751.2 Ω R g.1 Ω'
  let _ : Algebra aux_sym_7787 R' := ((algebraMap Ω' R').comp (algebraMap aux_sym_7787 Ω')).toAlgebra
  have : IsScalarTower aux_sym_7787 Ω' R' := .of_algebraMap_eq fun _ => rfl
  have h_step_24963 : AuxNs15 aux_sym_7787 Ω' := aux_lem_28220 j₀ f f₀.1
  have aux_sym_10732 : AuxNs15 Ω' R' := aux_lem_28220 j₁ g.1 f₁.1
  have h_step_32418 := (aux_sym_4751.1 Ω Ω' R' R j₁ g.1 aux_sym_3431 f₁).1
  obtain ⟨τ, _, t, ht⟩ := AuxNs6253.aux_exists_lem_105 h_step_24963
  obtain ⟨κ, _, y, hy⟩ := AuxNs6253.aux_exists_lem_105 g.1
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  have hy' := of_alg_hom_lem_135 f₁ hy
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 Ω' R' aux_sym_10732 κ _ hy').1
  obtain ⟨n, n0, hn⟩ := aux_sym_6313 Ω' R' τ κ t _ D h_step_24963 ht hD h_step_32418 (aux_decl_809 sub j₁ g f₁.1)
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' aux_sym_10732 (Fin n)
  let _ : Algebra aux_sym_7787 L' := ((algebraMap Ω' L').comp (algebraMap aux_sym_7787 Ω')).toAlgebra
  have : IsScalarTower aux_sym_7787 Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L' := ((algebraMap Ω' L').comp (algebraMap q Ω')).toAlgebra
  have : IsScalarTower q aux_sym_7787 L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply q aux_sym_7787 Ω' c)
  have : IsScalarTower q Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, aux_sym_3884, aux_sym_9400⟩ := hn L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := aux_lem_199 (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' aux_sym_10732 h_step_32418 L' _ ι' p').2.2.2.1 κ _ hy').1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra q L := ((algebraMap Ω L).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin aux_sym_7787 (range (v.restrictScalars q)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin aux_sym_7787 (range (v.restrictScalars q)) := aux_lem_16176 (algebraMap Ω' L') (adjoin aux_sym_7787 (range (v.restrictScalars q))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => aux_lem_16176 (RingHom.id _) (adjoin aux_sym_7787 (range (v.restrictScalars q))).toSubfield m1 (fun b m => ?_) ((i_union_eq_of_alg_hom_lem_2 p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact aux_lem_16176 (ι' i : R' →+* L') (adjoin aux_sym_7787 (range (v.restrictScalars q))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin aux_sym_7787 (range (v.restrictScalars q)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, aux_sym_2037, le⟩ := alg_hom_le_of_intermediate_field_lem_2 down aux_sym_7594 (f.trans (pow.2 Ω R g.1 aux_sym_3431 L _ ι p).1) (v.restrictScalars q) top W aux_sym_3884
  refine ⟨n, n0, L, _, _, ι, p, C, _, _, c, c.commutes, aux_sym_2037, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (aux_lem_29707 h).algebraMap
  have h_step_54887 (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : aux_sym_7787) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap aux_sym_7787 L' x) := of_ring_hom_alg_hom_lem_13 (algebraMap aux_sym_7787 L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply q aux_sym_7787 L', IsScalarTower.algebraMap_apply q Ω L']
    exact h_step_54887 _) (Algebra.IsAlgebraic.isAlgebraic (R := q) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (of_ring_hom_alg_hom_lem_13 (RingHom.id L') (fun d => aux_lem_17419 (RingHom.id _)
    (fun x => aux_lem_17419 (algebraMap Ω' L') hq (forall_mem_range.2 h_step_54887) (f₀.1.ge mem_top))
    (fun w n => aux_lem_17419 (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (aux_sym_9400.isAlgebraic _))

theorem fin (cmp : auxDef_10406) {k Ω₀ R₀ : Type} [Field k] [Field Ω₀] [Field R₀] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra k Ω] [Algebra Ω R] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : aux_sym_311 Ω j) (f : AuxNs15 q Ω₀) (f₀ : AuxNs15 Ω₀ R₀) (h_step_40872 : AuxNs360 Ω₀ R₀)
    (aux_sym_3431 : AuxNs360 Ω R) (g : auxDef_13048 Ω R) : ∃ n₀, ∀ n ≥ n₀, auxDef_3532 k Ω R (Fin n) fun L _ _ _ _ _ =>
      ∃ W : IntermediateField k L, auxDef_13048 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  have := aux_sym_7755 q k
  have := aux_sym_7755 q Ω₀
  have := aux_sym_7755 k Ω
  obtain ⟨n, n0, L₀, _, _, ι₀, p₀, C, _, _, c, hc, aux_sym_2037, al⟩ := aux_sym_363 aux_sym_7649 sub down aux_sym_4751 pow aux_sym_7594 aux_sym_6313 f h_step_40872 (down Ω₀ Ω R R₀ j f₀ fr g)
  refine ⟨n, fun n' le L _ _ _ _ ι p => ?_⟩
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := AuxNs6253.aux_exists_lem_105 f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := aux_lem_199 (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R g.1 aux_sym_3431 L _ ι p).2.2.2.1 κ _ (of_alg_hom_lem_135 fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ h_step_40872 L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := aux_lem_29707 (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => aux_sym_5283 sub (β e) aux_sym_2037, ⟨fun a => aux_lem_17419 (RingHom.id L) h1 (fun b m => ?_) ((i_union_eq_of_alg_hom_lem_2 p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine aux_lem_17419 (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    of_ring_hom_alg_hom_lem_13 ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => aux_lem_17419 (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => aux_lem_29707 (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end aux_sym_9017.AuxNs5970
