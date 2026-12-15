module

public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace ArtinGaloisInjectiveNs

open IntermediateField Arithmetic2.V TensorProduct

section Injective

variable {k S M : Type} [Field k] [CommRing S] [Algebra k S] [Field M] [Algebra k M]

private lemma mvpoly_poly_lin_indep_eq_lem_4 {β : Type} (b : Module.Basis β k S) (y : S →ₐ[k] M)
    (E : IntermediateField k M)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    LinearIndependent E (y ∘ b) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let φ := (Fintype.equivFin s).symm
  have h := hy _ (b ∘ Subtype.val ∘ φ)
    (b.linearIndependent.comp _ (Subtype.val_injective.comp φ.injective))
  exact (linearIndependent_equiv φ).mp h

private theorem inj_prop_of_lin_indep_lem_8 {R : Type} [CommRing R] [Algebra k R] (θ : R →ₐ[k] M)
    (hθ : Function.Injective θ) (y : S →ₐ[k] M) (E : IntermediateField k M) (hE : ∀ r, θ r ∈ E)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    Function.Injective (Algebra.TensorProduct.productMap θ y) := by
  let b := Module.Free.chooseBasis k S
  let B := Algebra.TensorProduct.basis R b
  have hb := mvpoly_poly_lin_indep_eq_lem_4 b y E hy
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
  have witt_subspace_eq_zero_lem_174 := linearIndependent_iff'.mp hb _ (fun β => (⟨θ (B.repr t β), hE _⟩ : E))
    (himage ▸ ht)
  have h_step_hyp_27416 : B.repr t = 0 := by
    ext β
    by_cases hβ : β ∈ (B.repr t).support
    · have := congrArg Subtype.val (witt_subspace_eq_zero_lem_174 β hβ)
      exact hθ (by simpa using this)
    · simpa using hβ
  simpa using h_step_hyp_27416

end Injective

section IsArtinGaloisExistsPred284

variable {F L : Type} [Field F] [Field L] [Algebra F L] (R : Subalgebra F L) (ev : R →ₐ[F] F)

private def localRing : Subring L where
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

private theorem norm_iff_lem_94 {a : L} :
    a ∈ localRing R ev ↔ ∃ r s : R, ev s ≠ 0 ∧ a * s = r := Iff.rfl

open Classical in
private def IsArtinGaloisExistsPred44 (a : L) : F :=
  if h : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 then ev h.choose.1 / ev h.choose.2 else 0

private theorem artin_galois_eq_lem_5066 {a : L} {r s : R} (hs : ev s ≠ 0) (h : a * s = r) :
    IsArtinGaloisExistsPred44 R ev a = ev r / ev s := by
  have hx : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 := ⟨(r, s), hs, h⟩
  rw [IsArtinGaloisExistsPred44, dite_eq_left hx]
  obtain ⟨hp, hp'⟩ := hx.choose_spec
  have hrs : hx.choose.1 * s = r * hx.choose.2 := Subtype.ext (by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← hp', ← h]
    ring)
  rw [div_eq_div_iff hp hs, ← map_mul, ← map_mul, hrs]

private theorem artin_galois_mem_lem_1022 (r : R) : (r : L) ∈ localRing R ev :=
  (norm_iff_lem_94 R ev).2 ⟨r, 1, by simp, by simp⟩

private theorem artin_galois_eq_lem_7486 (r : R) : IsArtinGaloisExistsPred44 R ev r = ev r := by
  rw [artin_galois_eq_lem_5066 R ev (r := r) (s := 1) (by simp) (by simp), map_one, div_one]

private def artinGaloisDef_422 : localRing R ev →+* F where
  toFun a := IsArtinGaloisExistsPred44 R ev a.1
  map_one' := by
    change IsArtinGaloisExistsPred44 R ev 1 = 1
    rw [artin_galois_eq_lem_5066 R ev (r := 1) (s := 1) (by simp) (by simp), map_one, div_one]
  map_mul' a b := by
    change IsArtinGaloisExistsPred44 R ev (a.1 * b.1) = IsArtinGaloisExistsPred44 R ev a.1 * IsArtinGaloisExistsPred44 R ev b.1
    obtain ⟨r, s, hs, h⟩ := (norm_iff_lem_94 R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (norm_iff_lem_94 R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : a.1 * b.1 * ((s * s' : R) : L) = ((r * r' : R) : L) := by
      simp only [MulMemClass.coe_mul]
      rw [← h, ← h']
      ring
    rw [artin_galois_eq_lem_5066 R ev hss hab, artin_galois_eq_lem_5066 R ev hs h, artin_galois_eq_lem_5066 R ev hs' h',
      map_mul, map_mul,
      mul_div_mul_comm]
  map_zero' := by
    change IsArtinGaloisExistsPred44 R ev 0 = 0
    rw [artin_galois_eq_lem_5066 R ev (r := 0) (s := 1) (by simp) (by simp), map_zero, zero_div]
  map_add' a b := by
    change IsArtinGaloisExistsPred44 R ev (a.1 + b.1) = IsArtinGaloisExistsPred44 R ev a.1 + IsArtinGaloisExistsPred44 R ev b.1
    obtain ⟨r, s, hs, h⟩ := (norm_iff_lem_94 R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (norm_iff_lem_94 R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : (a.1 + b.1) * ((s * s' : R) : L) = ((r * s' + r' * s : R) : L) := by
      simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
      rw [← h, ← h']
      ring
    rw [artin_galois_eq_lem_5066 R ev hss hab, artin_galois_eq_lem_5066 R ev hs h, artin_galois_eq_lem_5066 R ev hs' h',
      map_add, map_mul,
      map_mul, map_mul, div_add_div _ _ hs hs']
    ring

private theorem matrix_linear_eq_lem_226 {a : L} (ha : a ∈ localRing R ev) :
    (⟨localRing R ev, artinGaloisDef_422 R ev⟩ : CoreArithmeticNs62 L F).val a = IsArtinGaloisExistsPred44 R ev a := by
  rw [CoreArithmeticNs62.val, dite_eq_left ha]
  rfl

end IsArtinGaloisExistsPred284

section Points

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {D : Derivation F K K}
  {ι : Type} [DecidableEq ι] (P : MatrixLinearDefsNs2 D ι) (O : ι → points_2 F K)

private def artinGaloisDef_1084 (Q : points_2 F K) : Subalgebra F K :=
  { (Q.1 : ValuationSubring K).toSubring with algebraMap_mem' := Q.2.1 }

private def mvpolyPolyDef_444 (Q : points_2 F K) (φ : Q.1 →+* F) (hφ : ∀ f, φ f = value_2 Q f)
    (hc : ∀ c : F, value_2 Q (algebraMap F K c) = c) : artinGaloisDef_1084 Q →ₐ[F] F where
  toFun f := φ ⟨f.1, f.2⟩
  map_one' := φ.map_one
  map_mul' _ _ := φ.map_mul _ _
  map_zero' := φ.map_zero
  map_add' _ _ := φ.map_add _ _
  commutes' c := (hφ _).trans (hc c)

private def schemesCurvesDef_512 (j : ι) : artinGaloisDef_1084 (O j) →ₐ[F] P.L := (P.x j).comp (artinGaloisDef_1084 (O j)).val

private def artinGaloisDef_796 (S : Set ι) : Subalgebra F P.L :=
  Algebra.adjoin F (⋃ j ∈ S, Set.range (schemesCurvesDef_512 P O j))

omit [NumberField F] in
private theorem artin_galois_mem_lem_80 {S : Set ι} {j : ι} (hj : j ∈ S) (f : artinGaloisDef_1084 (O j)) :
    schemesCurvesDef_512 P O j f ∈ artinGaloisDef_796 P O S :=
  Algebra.subset_adjoin (Set.mem_biUnion hj ⟨f, rfl⟩)

omit [NumberField F] in
private theorem artin_galois_le_lem_282 {S T : Set ι} (h : S ⊆ T) :
    artinGaloisDef_796 P O S ≤ (P.core_arithmetic_prop_lem_12 T).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
  intro j hj f
  exact subset_adjoin F _ (Set.mem_biUnion (h hj) ⟨f.1, rfl⟩)

omit [NumberField F] in
private theorem lin_indep_prop_lem_90 (i : ι) (n : ℕ) (f : Fin n → artinGaloisDef_1084 (O i))
    (hf : LinearIndependent F f) : LinearIndependent (P.core_arithmetic_prop_lem_12 {i}ᶜ) (schemesCurvesDef_512 P O i ∘ f) :=
  P.independent i n (Subtype.val ∘ f) (hf.map' (artinGaloisDef_1084 (O i)).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective))

omit [NumberField F] in
private theorem artin_galois_mem_lem_628 (e : ∀ j, artinGaloisDef_1084 (O j) →ₐ[F] F) (S : Finset ι) :
    ∃ ev : artinGaloisDef_796 P O (S : Set ι) →ₐ[F] F,
      ∀ j (hj : j ∈ (S : Set ι)) f, ev ⟨schemesCurvesDef_512 P O j f, artin_galois_mem_lem_80 P O hj f⟩ = e j f := by
  induction S using Finset.induction_on with
  | empty =>
    have h : artinGaloisDef_796 P O ((∅ : Finset ι) : Set ι) = ⊥ := by simp [artinGaloisDef_796]
    exact ⟨(Algebra.botEquiv F P.L).toAlgHom.comp (Subalgebra.equivOfEq _ _ h).toAlgHom,
      fun j hj => by simp at hj⟩
  | insert i S hi ih =>
    obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := ih
    have hS : (S : Set ι) ⊆ {i}ᶜ := fun j hj h =>
      hi (by rw [Set.mem_singleton_iff.mp h] at hj; exact hj)
    let μ := Algebra.TensorProduct.productMap (artinGaloisDef_796 P O (S : Set ι)).val (schemesCurvesDef_512 P O i)
    have hμ : Function.Injective μ := inj_prop_of_lin_indep_lem_8 _ Subtype.val_injective (schemesCurvesDef_512 P O i)
      (P.core_arithmetic_prop_lem_12 {i}ᶜ) (fun r => artin_galois_le_lem_282 P O hS r.2) (lin_indep_prop_lem_90 P O i)
    have hrange : μ.range = artinGaloisDef_796 P O (insert i S : Finset ι) := by
      rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val]
      unfold artinGaloisDef_796
      rw [Finset.coe_insert, Set.biUnion_insert, Algebra.adjoin_union, ← AlgHom.coe_range,
        Algebra.adjoin_eq, sup_comm]
    let E := (Subalgebra.equivOfEq _ _ hrange.symm).trans (AlgEquiv.ofInjective μ hμ).symm
    have hE : ∀ (r : artinGaloisDef_796 P O ((insert i S : Finset ι) : Set ι)) t, μ t = r → E r = t :=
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
    · rw [hE _ (⟨schemesCurvesDef_512 P O j f, artin_galois_mem_lem_80 P O hj f⟩ ⊗ₜ 1) (by simp [μ])]
      simp [matrix_linear_eq_of_mvpoly_poly_lem_12 j hj f]

omit [NumberField F] in
private theorem deriv_supp_mem_of_mvpoly_poly_lem (hD : ∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) (S : Set ι) (i : ι) {a : P.L}
    (ha : a ∈ artinGaloisDef_796 P O S) : P.pd i a ∈ artinGaloisDef_796 P O S := by
  unfold artinGaloisDef_796 at ha ⊢
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, hj, f, rfl⟩ := ha
    change P.pd i (P.x j f.1) ∈ _
    rw [P.prop_fld_2364]
    split_ifs with h
    · subst h
      exact artin_galois_mem_lem_80 P O hj ⟨D f.1, hD i f.1 f.2⟩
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

end ArtinGaloisInjectiveNs

open ArtinGaloisInjectiveNs Arithmetic2.V in
theorem artin_galois_eq_lem_7364 : IsArtinGaloisEqPred1620 := by
  intro h_subset_hyp_122 F K _ _ _ _ D ι _ _ P O hD
  choose φ hφ hc _ using fun i => (h_subset_hyp_122 F K).1 (O i)
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := artin_galois_mem_lem_628 P O (fun i => mvpolyPolyDef_444 (O i) (φ i) (hφ i) (hc i)) Finset.univ
  have hmem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ artinGaloisDef_796 P O ((Finset.univ : Finset ι) : Set ι) :=
    fun i f hf => artin_galois_mem_lem_80 P O (S := ((Finset.univ : Finset ι) : Set ι)) (by simp) ⟨f, hf⟩
  refine ⟨⟨localRing _ ev, artinGaloisDef_422 _ ev⟩, ⟨fun i f hf => ?_, fun c => ?_, fun i a ha => ?_,
    fun a ha core_arithmetic_eq_lem_15176 => ?_⟩⟩
  · have hA := artin_galois_mem_lem_1022 _ ev ⟨_, hmem i f hf⟩
    refine ⟨hA, ?_⟩
    rw [matrix_linear_eq_lem_226 _ ev hA, artin_galois_eq_lem_7486]
    exact (matrix_linear_eq_of_mvpoly_poly_lem_12 i (by simp) ⟨f, hf⟩).trans (hφ i ⟨f, hf⟩)
  · have hA := artin_galois_mem_lem_1022 _ ev (algebraMap F _ c)
    refine ⟨hA, ?_⟩
    exact (matrix_linear_eq_lem_226 _ ev hA).trans ((artin_galois_eq_lem_7486 _ ev _).trans (AlgHom.commutes ev c))
  · obtain ⟨r, s, hs, h⟩ := (norm_iff_lem_94 _ ev).1 ha
    have h1 := congrArg (P.pd i) h
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    refine (norm_iff_lem_94 _ ev).2 ⟨⟨P.pd i r, deriv_supp_mem_of_mvpoly_poly_lem P O hD _ i r.2⟩ * s -
      r * ⟨P.pd i s, deriv_supp_mem_of_mvpoly_poly_lem P O hD _ i s.2⟩, s * s, by simp [hs], ?_⟩
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub]
    rw [← h1, ← h]
    ring
  · obtain ⟨r, s, hs, h⟩ := (norm_iff_lem_94 _ ev).1 ha
    rw [matrix_linear_eq_lem_226 _ ev ha, artin_galois_eq_lem_5066 _ ev hs h] at core_arithmetic_eq_lem_15176
    have hr : ev r ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176 (by rw [h0, zero_div])
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      exact hr (by rw [show r = 0 from Subtype.ext h.symm, map_zero])
    refine (norm_iff_lem_94 _ ev).2 ⟨s, r, hr, ?_⟩
    rw [← h, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

end Corollaries.Curves
