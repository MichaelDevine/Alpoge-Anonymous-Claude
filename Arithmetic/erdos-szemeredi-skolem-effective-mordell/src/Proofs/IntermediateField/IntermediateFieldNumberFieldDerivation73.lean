module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace IntermediateFieldNumberFieldNs15

open IntermediateField aux_sym_5167.V TensorProduct

section Injective

variable {k S M : Type} [Field k] [CommRing S] [Algebra k S] [Field M] [Algebra k M]

private lemma lin_indep_lem_74 {β : Type} (b : Module.Basis β k S) (y : S →ₐ[k] M)
    (E : IntermediateField k M)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    LinearIndependent E (y ∘ b) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let φ := (Fintype.equivFin s).symm
  have h := hy _ (b ∘ Subtype.val ∘ φ)
    (b.linearIndependent.comp _ (Subtype.val_injective.comp φ.injective))
  exact (linearIndependent_equiv φ).mp h

private theorem aux_injective_lem_218 {R : Type} [CommRing R] [Algebra k R] (θ : R →ₐ[k] M)
    (hθ : Function.Injective θ) (y : S →ₐ[k] M) (E : IntermediateField k M) (hE : ∀ r, θ r ∈ E)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    Function.Injective (Algebra.TensorProduct.productMap θ y) := by
  let b := Module.Free.chooseBasis k S
  let B := Algebra.TensorProduct.basis R b
  have hb := lin_indep_lem_74 b y E hy
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hsum : t = ∑ β ∈ (B.repr t).support, B.repr t β • B β := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rfl
  have himage : Algebra.TensorProduct.productMap θ y t =
      ∑ β ∈ (B.repr t).support, (⟨θ (B.repr t β), hE _⟩ : E) • (y ∘ b) β := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def]
    rfl
  have aux_sym_6647 := linearIndependent_iff'.mp hb _ (fun β => (⟨θ (B.repr t β), hE _⟩ : E))
    (himage ▸ ht)
  have h_step_24246 : B.repr t = 0 := by
    ext β
    by_cases hβ : β ∈ (B.repr t).support
    · have := congrArg Subtype.val (aux_sym_6647 β hβ)
      exact hθ (by simpa using this)
    · simpa using hβ
  simpa using h_step_24246

end Injective

section auxDef_7692

variable {F L : Type} [Field F] [Field L] [Algebra F L] (R : Subalgebra F L) (ev : R →ₐ[F] F)

private def aux_sym_5398 : Subring L where
  carrier := {a | ∃ r s : R, ev s ≠ 0 ∧ a * s = r}
  mul_mem' := by
    rintro a b ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * r', s * s', by simp [hs, hs'], ?_⟩
    simp only [MulMemClass.coe_mul]
    rw [← h, ← h']
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * s' + r' * s, s * s', by simp [hs, hs'], ?_⟩
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨r, s, hs, h⟩
    refine ⟨-r, s, hs, ?_⟩
    simp only [NegMemClass.coe_neg]
    rw [← h]
    ring

private theorem aux_iff_lem_2026 {a : L} :
    a ∈ aux_sym_5398 R ev ↔ ∃ r s : R, ev s ≠ 0 ∧ a * s = r := Iff.rfl

open Classical in
private def auxDef_1370 (a : L) : F :=
  if h : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 then ev h.choose.1 / ev h.choose.2 else 0

private theorem aux_eq_lem_8171 {a : L} {r s : R} (hs : ev s ≠ 0) (h : a * s = r) :
    auxDef_1370 R ev a = ev r / ev s := by
  have hx : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 := ⟨(r, s), hs, h⟩
  rw [auxDef_1370, dite_eq_left hx]
  obtain ⟨hp, hp'⟩ := hx.choose_spec
  have hrs : hx.choose.1 * s = r * hx.choose.2 := Subtype.ext (by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← hp', ← h]
    ring)
  rw [div_eq_div_iff hp hs, ← map_mul, ← map_mul, hrs]

private theorem aux_mem_lem_2045 (r : R) : (r : L) ∈ aux_sym_5398 R ev :=
  (aux_iff_lem_2026 R ev).2 ⟨r, 1, by simp, by simp⟩

private theorem aux_eq_lem_11893 (r : R) : auxDef_1370 R ev r = ev r := by
  rw [aux_eq_lem_8171 R ev (r := r) (s := 1) (by simp) (by simp), map_one, div_one]

private def ringHomDef_37 : aux_sym_5398 R ev →+* F where
  toFun a := auxDef_1370 R ev a.1
  map_one' := by
    change auxDef_1370 R ev 1 = 1
    rw [aux_eq_lem_8171 R ev (r := 1) (s := 1) (by simp) (by simp), map_one, div_one]
  map_mul' a b := by
    change auxDef_1370 R ev (a.1 * b.1) = auxDef_1370 R ev a.1 * auxDef_1370 R ev b.1
    obtain ⟨r, s, hs, h⟩ := (aux_iff_lem_2026 R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (aux_iff_lem_2026 R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : a.1 * b.1 * ((s * s' : R) : L) = ((r * r' : R) : L) := by
      simp only [MulMemClass.coe_mul]
      rw [← h, ← h']
      ring
    rw [aux_eq_lem_8171 R ev hss hab, aux_eq_lem_8171 R ev hs h, aux_eq_lem_8171 R ev hs' h',
      map_mul, map_mul,
      mul_div_mul_comm]
  map_zero' := by
    change auxDef_1370 R ev 0 = 0
    rw [aux_eq_lem_8171 R ev (r := 0) (s := 1) (by simp) (by simp), map_zero, zero_div]
  map_add' a b := by
    change auxDef_1370 R ev (a.1 + b.1) = auxDef_1370 R ev a.1 + auxDef_1370 R ev b.1
    obtain ⟨r, s, hs, h⟩ := (aux_iff_lem_2026 R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (aux_iff_lem_2026 R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : (a.1 + b.1) * ((s * s' : R) : L) = ((r * s' + r' * s : R) : L) := by
      simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
      rw [← h, ← h']
      ring
    rw [aux_eq_lem_8171 R ev hss hab, aux_eq_lem_8171 R ev hs h, aux_eq_lem_8171 R ev hs' h',
      map_add, map_mul,
      map_mul, map_mul, div_add_div _ _ hs hs']
    ring

private theorem aux_lem_611 {a : L} (ha : a ∈ aux_sym_5398 R ev) :
    (⟨aux_sym_5398 R ev, ringHomDef_37 R ev⟩ : AuxStruct13 L F).val a = auxDef_1370 R ev a := by
  rw [AuxStruct13.val, dite_eq_left ha]
  rfl

end auxDef_7692

section Points

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {D : Derivation F K K}
  {ι : Type} [DecidableEq ι] (P : AuxNs216 D ι) (O : ι → aux_decl_252 F K)

private def subalgebraDef_20 (Q : aux_decl_252 F K) : Subalgebra F K :=
  { (Q.1 : ValuationSubring K).toSubring with algebraMap_mem' := Q.2.1 }

private def ringHomDef_45 (Q : aux_decl_252 F K) (φ : Q.1 →+* F) (hφ : ∀ f, φ f = aux_sym_42 Q f)
    (hc : ∀ c : F, aux_sym_42 Q (algebraMap F K c) = c) : subalgebraDef_20 Q →ₐ[F] F where
  toFun f := φ ⟨f.1, f.2⟩
  map_one' := φ.map_one
  map_mul' _ _ := φ.map_mul _ _
  map_zero' := φ.map_zero
  map_add' _ _ := φ.map_add _ _
  commutes' c := (hφ _).trans (hc c)

private def auxDef_7842 (j : ι) : subalgebraDef_20 (O j) →ₐ[F] P.L := (P.x j).comp (subalgebraDef_20 (O j)).val

private def subalgebraIUnionDef (S : Set ι) : Subalgebra F P.L :=
  Algebra.adjoin F (⋃ j ∈ S, Set.range (auxDef_7842 P O j))

omit [NumberField F] in
private theorem aux_mem_lem_115 {S : Set ι} {j : ι} (hj : j ∈ S) (f : subalgebraDef_20 (O j)) :
    auxDef_7842 P O j f ∈ subalgebraIUnionDef P O S :=
  Algebra.subset_adjoin (Set.mem_biUnion hj ⟨f, rfl⟩)

omit [NumberField F] in
private theorem aux_le_lem_892 {S T : Set ι} (h : S ⊆ T) :
    subalgebraIUnionDef P O S ≤ (P.aux_sym_60 T).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
  intro j hj f
  exact subset_adjoin F _ (Set.mem_biUnion (h hj) ⟨f.1, rfl⟩)

omit [NumberField F] in
private theorem lin_indep_lem_65 (i : ι) (n : ℕ) (f : Fin n → subalgebraDef_20 (O i))
    (hf : LinearIndependent F f) : LinearIndependent (P.aux_sym_60 {i}ᶜ) (auxDef_7842 P O i ∘ f) :=
  P.independent i n (Subtype.val ∘ f) (hf.map' (subalgebraDef_20 (O i)).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective))

omit [NumberField F] in
private theorem alg_hom_eq_of_finset_lem_2 (e : ∀ j, subalgebraDef_20 (O j) →ₐ[F] F) (S : Finset ι) :
    ∃ ev : subalgebraIUnionDef P O (S : Set ι) →ₐ[F] F,
      ∀ j (hj : j ∈ (S : Set ι)) f, ev ⟨auxDef_7842 P O j f, aux_mem_lem_115 P O hj f⟩ = e j f := by
  induction S using Finset.induction_on with
  | empty =>
    have h : subalgebraIUnionDef P O ((∅ : Finset ι) : Set ι) = ⊥ := by simp [subalgebraIUnionDef]
    exact ⟨(Algebra.botEquiv F P.L).toAlgHom.comp (Subalgebra.equivOfEq _ _ h).toAlgHom,
      fun j hj => by simp at hj⟩
  | insert i S hi ih =>
    obtain ⟨ev, aux_sym_398⟩ := ih
    have hS : (S : Set ι) ⊆ {i}ᶜ := fun j hj h =>
      hi (by rw [Set.mem_singleton_iff.mp h] at hj; exact hj)
    let μ := Algebra.TensorProduct.productMap (subalgebraIUnionDef P O (S : Set ι)).val (auxDef_7842 P O i)
    have hμ : Function.Injective μ := aux_injective_lem_218 _ Subtype.val_injective (auxDef_7842 P O i)
      (P.aux_sym_60 {i}ᶜ) (fun r => aux_le_lem_892 P O hS r.2) (lin_indep_lem_65 P O i)
    have hrange : μ.range = subalgebraIUnionDef P O (insert i S : Finset ι) := by
      rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val]
      unfold subalgebraIUnionDef
      rw [Finset.coe_insert, Set.biUnion_insert, Algebra.adjoin_union, ← AlgHom.coe_range,
        Algebra.adjoin_eq, sup_comm]
    let E := (Subalgebra.equivOfEq _ _ hrange.symm).trans (AlgEquiv.ofInjective μ hμ).symm
    have hE : ∀ (r : subalgebraIUnionDef P O ((insert i S : Finset ι) : Set ι)) t, μ t = r → E r = t :=
      fun r t h => hμ (by
        rw [h]
        change ((AlgEquiv.ofInjective μ hμ) ((AlgEquiv.ofInjective μ hμ).symm _) : P.L) = _
        rw [AlgEquiv.apply_symm_apply]
        rfl)
    refine ⟨(Algebra.TensorProduct.productMap ev (e i)).comp E.toAlgHom, fun j hj f => ?_⟩
    change Algebra.TensorProduct.productMap ev (e i) (E _) = _
    rw [Finset.coe_insert, Set.mem_insert_iff] at hj
    rcases hj with rfl | hj
    · rw [hE _ (1 ⊗ₜ f) (by simp [μ])]
      simp
    · rw [hE _ (⟨auxDef_7842 P O j f, aux_mem_lem_115 P O hj f⟩ ⊗ₜ 1) (by simp [μ])]
      simp [aux_sym_398 j hj f]

omit [NumberField F] in
private theorem aux_mem_lem_1232 (hD : ∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) (S : Set ι) (i : ι) {a : P.L}
    (ha : a ∈ subalgebraIUnionDef P O S) : P.pd i a ∈ subalgebraIUnionDef P O S := by
  unfold subalgebraIUnionDef at ha ⊢
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, hj, f, rfl⟩ := ha
    change P.pd i (P.x j f.1) ∈ _
    rw [P.fld_2950]
    split_ifs with h
    · subst h
      exact aux_mem_lem_115 P O hj ⟨D f.1, hD i f.1 f.2⟩
    · exact zero_mem _
  | algebraMap c =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

end Points

end IntermediateFieldNumberFieldNs15

open IntermediateFieldNumberFieldNs15 aux_sym_5167.V in
theorem aux_lem_23517 : auxDef_10367 := by
  intro h_step_22745 F K _ _ _ _ D ι _ _ P O hD
  choose φ hφ hc _ using fun i => (h_step_22745 F K).1 (O i)
  obtain ⟨ev, aux_sym_398⟩ := alg_hom_eq_of_finset_lem_2 P O (fun i => ringHomDef_45 (O i) (φ i) (hφ i) (hc i)) Finset.univ
  have hmem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ subalgebraIUnionDef P O ((Finset.univ : Finset ι) : Set ι) :=
    fun i f hf => aux_mem_lem_115 P O (S := ((Finset.univ : Finset ι) : Set ι)) (by simp) ⟨f, hf⟩
  refine ⟨⟨aux_sym_5398 _ ev, ringHomDef_37 _ ev⟩, ⟨fun i f hf => ?_, fun c => ?_, fun i a ha => ?_,
    fun a ha aux_sym_6589 => ?_⟩⟩
  · have hA := aux_mem_lem_2045 _ ev ⟨_, hmem i f hf⟩
    refine ⟨hA, ?_⟩
    rw [aux_lem_611 _ ev hA, aux_eq_lem_11893]
    exact (aux_sym_398 i (by simp) ⟨f, hf⟩).trans (hφ i ⟨f, hf⟩)
  · have hA := aux_mem_lem_2045 _ ev (algebraMap F _ c)
    refine ⟨hA, ?_⟩
    exact (aux_lem_611 _ ev hA).trans ((aux_eq_lem_11893 _ ev _).trans (AlgHom.commutes ev c))
  · obtain ⟨r, s, hs, h⟩ := (aux_iff_lem_2026 _ ev).1 ha
    have h1 := congrArg (P.pd i) h
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    refine (aux_iff_lem_2026 _ ev).2 ⟨⟨P.pd i r, aux_mem_lem_1232 P O hD _ i r.2⟩ * s -
      r * ⟨P.pd i s, aux_mem_lem_1232 P O hD _ i s.2⟩, s * s, by simp [hs], ?_⟩
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub]
    rw [← h1, ← h]
    ring
  · obtain ⟨r, s, hs, h⟩ := (aux_iff_lem_2026 _ ev).1 ha
    rw [aux_lem_611 _ ev ha, aux_eq_lem_8171 _ ev hs h] at aux_sym_6589
    have hr : ev r ≠ 0 := fun h0 => aux_sym_6589 (by rw [h0, zero_div])
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      exact hr (by rw [show r = 0 from Subtype.ext h.symm, map_zero])
    refine (aux_iff_lem_2026 _ ev).2 ⟨s, r, hr, ?_⟩
    rw [← h, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

end AuxNs3019.AuxNs6255
