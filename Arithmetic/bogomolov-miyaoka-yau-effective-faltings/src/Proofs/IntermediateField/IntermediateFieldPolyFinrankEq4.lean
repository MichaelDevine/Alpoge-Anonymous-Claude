module
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomEq3
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq11
public import Proofs.IntermediateField.IntermediateFieldPolyFinsuppEq2
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankNeZero2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}

theorem alg_hom_of_poly_lem_10 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem alg_hom_eq_of_poly_lem_7 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem poly_lt_lem_18 {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem aux_eq_lem_15525 {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    sumDef_201 e la ∈ R.W ∧ R.aux_sym_269 (sumDef_201 e la) = sumDef_201 (fun a => R.aux_sym_269 (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.aux_sym_269 (m : L) = m := fun m => by
    have h := R.aux_eq_lem_8651 (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold sumDef_201
  rw [R.sum_eq_of_finset_lem_95 fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.aux_eq_lem_5377 (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] {sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288} {A : aux_sym_4569 k L} {s : Fin 3 → L}

theorem AuxNs2483.aux_lem_15636 (aux_sym_2720 : R.AuxNs2483 sp) {f : L} (hf : f ∈ aux_sym_2217 A) {P : aux_sym_360 k L}
    (hP : AuxNs2323 (A.mapDomain sp) (R.aux_sym_269 f) (sp P)) : AuxNs2323 A f P := by
  have h0 : R.aux_sym_269 f ≠ 0 := hP.aux_sym_356
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (aux_iff_lem_1670 aux_sym_706).2 (aux_sym_2720.aux_eq_lem_5848 hf h0 ((aux_iff_lem_1670 h0).1 hP))

theorem AuxNs2483.finrank_eq_lem_45 (aux_sym_2720 : R.AuxNs2483 sp) (hs : ∀ i, s i ∈ aux_sym_2217 A)
    (hW : ∀ i, s i ∈ R.W) (hc : AuxStruct170 (A.mapDomain sp) fun i => R.aux_sym_269 (s i)) :
    AuxStruct170 A s ∧ auxDef_13601 s ∈ R.W ∧ R.aux_sym_269 (auxDef_2065 s) = auxDef_2065 (fun i => R.aux_sym_269 (s i)) ∧
      R.aux_sym_269 (auxDef_13601 s) = auxDef_13601 (fun i => R.aux_sym_269 (s i)) ∧
      R.AuxNs564 (auxDef_2065 s) fun j : Fin (finrank k⟮auxDef_2065 s⟯ L) => auxDef_13601 s ^ (j : ℕ) := by
  have hc0 := hc.aux_sym_356
  have h0 : R.valuationDef (s 0) = 1 := R.aux_iff_lem_649.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.aux_eq_lem_11679 (hW 1) h0
  obtain ⟨h_step_4077, hyr⟩ := R.aux_eq_lem_11679 (hW 2) h0
  have h_step_17871 : R.aux_sym_269 (auxDef_2065 s) = auxDef_2065 fun i => R.aux_sym_269 (s i) := hxr
  have h_step_18875 : auxDef_2065 s ∈ R.W := hxW
  have h_step_29099 : auxDef_13601 s ∈ R.W := h_step_4077
  have h_step_11156 : R.aux_sym_269 (auxDef_13601 s) = auxDef_13601 fun i => R.aux_sym_269 (s i) := hyr
  have aux_sym_8036 : ∀ i, R.aux_sym_269 (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have h_step_31574 : ∀ P, AuxNs2323 A (s 0) P ∨ AuxNs2323 A (s 1) P := fun P =>
    (hc.free (sp P)).imp (aux_sym_2720.aux_lem_15636 (hs 0)) (aux_sym_2720.aux_lem_15636 (hs 1))
  have aux_sym_6778 : Transcendental aux_sym_1352 (R.aux_sym_269 (auxDef_2065 s)) := h_step_17871 ▸ hc.transcendental
  have aux_sym_5302 : R.AuxNs4300 (auxDef_2065 s) := by
    refine ⟨h_step_18875, aux_sym_6778, ?_⟩
    have h1 := hc.finrank_eq_lem
    have h2 : ((aux_sym_3308 k (s 1 / s 0))⁻).degree = finrank k⟮auxDef_2065 s⟯ L :=
      finrank_eq_lem_58 (aux_lem_4948 aux_sym_6778)
    rw [aux_eq_lem_4105 (hs 0) (hs 1) (aux_sym_8036 0 hc0.1) (aux_sym_8036 1 hc0.2) h_step_31574, map_add, aux_lem_19154, zero_add] at h2
    rw [aux_eq_lem_97, ← h_step_17871] at h1
    exact_mod_cast h1.trans h2
  have hfr := aux_sym_5302.finrank_lem_4 h_step_29099 (by rw [h_step_17871, h_step_11156]; exact hc.aux_sym_5582)
  refine ⟨⟨hs, h_step_31574, aux_lem_4948 aux_sym_6778, ?_⟩, h_step_29099, h_step_17871, h_step_11156, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮auxDef_2065 s⟯ (Set.range fun j : Fin (finrank k⟮auxDef_2065 s⟯ L) =>
      auxDef_13601 s ^ (j : ℕ)) := by
    rw [hfr.submodule_eq_lem_31]
    trivial
  have hle : k⟮auxDef_2065 s⟯ ≤ adjoin k {auxDef_2065 s, auxDef_13601 s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem AuxNs2483.poly_alg_hom_eq_lem_22 [CharZero k] (aux_sym_2720 : R.AuxNs2483 sp)
    (hs : ∀ i, s i ∈ aux_sym_2217 A) (hW : ∀ i, s i ∈ R.W) {aux_sym_10304 : aux_sym_1352[X][Y]}
    (hc : AuxNs5568 (A.mapDomain sp) (fun i => R.aux_sym_269 (s i)) aux_sym_10304) :
    ∃ G : R.algHomComapDef_15[X][Y], AuxNs5568 A s (G.map (mapRingHom (algebraMap R.algHomComapDef_15 k))) ∧
      G.map (mapRingHom R.aux_sym_10811) = aux_sym_10304 ∧ R.AuxNs456 (auxDef_2065 s) ∧
      R.valuationDef (aevalAeval (auxDef_2065 s) (auxDef_13601 s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, h_step_4077, hxr, hyr, hfr⟩ := aux_sym_2720.finrank_eq_lem_45 hs hW hc.toAuxStruct170
  have aux_sym_8921 : (aux_sym_10304.natDegree : ℤ) = A.degree := by rw [hc.poly_eq_lem_2, aux_eq_lem_97]
  have hpos := hc.aux_sym_3472.poly_lt_lem
  obtain ⟨aux_sym_4746, h_step_41509⟩ := hch.aux_exists_lem_545 (by rw [← aux_sym_8921, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : aux_sym_4746.natDegree = finrank k⟮auxDef_2065 s⟯ L := h_step_41509.aux_sym_3472.natDegree_eq
  have h_step_16576 : aux_sym_4746.Monic := h_step_41509.aux_sym_3472.monic
  rw [← hn] at hfr
  have hq := poly_lt_lem_18 h_step_16576
  have hqW : aevalAeval (auxDef_2065 s) (auxDef_13601 s) (X ^ aux_sym_4746.natDegree - aux_sym_4746) ∈ R.W := by
    rw [map_sub, h_step_41509.aux_sym_3472.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem h_step_4077 _
  have hqc := (hfr.coeff_iff_of_poly_lem_7 hq).1 hqW
  have hc0 : ∀ j i, (aux_sym_4746.coeff j).coeff i ∈ R.algHomComapDef_15 := fun j i => by
    have h : aux_sym_4746 = X ^ aux_sym_4746.natDegree - (X ^ aux_sym_4746.natDegree - aux_sym_4746) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := poly_alg_hom_eq_of_coeff_lem_2 hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.algHomComapDef_15 k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have h_step_40784 : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ h_step_16576)
  have h_step_53182 : G.natDegree = aux_sym_4746.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have aux_sym_398 : aevalAeval (auxDef_2065 s) (auxDef_13601 s) G = aevalAeval (auxDef_2065 s) (auxDef_13601 s) aux_sym_4746 := by
    rw [← hG, alg_hom_of_poly_lem_10]
  have hxW := hfr.fld_2138.mem
  have hres := R.mem_of_poly_lem_5 hxW h_step_4077 G
  have h_step_4260 : G.map (mapRingHom R.aux_sym_10811) = aux_sym_10304 := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.aux_sym_3472.monic (h_step_40784.map _) ?_ ?_
    · rw [← hc.aux_sym_3472.aux_iff_lem_739, ← hxr, ← hyr, ← hres.2, aux_sym_398, h_step_41509.aux_sym_3472.aeval_eq_zero]
      simp
    · rw [h_step_40784.natDegree_map, h_step_53182, hn, hc.aux_sym_3472.natDegree_eq, ← hxr, hfr.fld_2138.finrank_eq]
  refine ⟨G, hG ▸ h_step_41509, h_step_4260, hfr.fld_2138.aux_lem_598 h_step_41509.aux_sym_4098 (hxr ▸ hc.aux_sym_4098), ?_⟩
  refine R.aux_iff_lem_649.1 ?_
  rw [(R.mem_of_poly_lem_5 hxW h_step_4077 (derivative G)).2, ← derivative_map, h_step_4260, hxr, hyr]
  exact hc.aux_sym_3472.aux_iff_lem_940.2 hc.aux_sym_4098

theorem AuxNs2483.alg_hom_of_poly_lem_4 (aux_sym_2720 : R.AuxNs2483 sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.algHomComapDef_15[X][Y]} (hG : AuxNs5568 A s (G.map (mapRingHom (algebraMap R.algHomComapDef_15 k))))
    (hc : AuxNs5568 (A.mapDomain sp) (fun i => R.aux_sym_269 (s i)) (G.map (mapRingHom R.aux_sym_10811))) {P : aux_sym_360 k L}
    (hP : AuxNs6688 (auxDef_2065 fun i => R.aux_sym_269 (s i)) (auxDef_13601 fun i => R.aux_sym_269 (s i))
      (G.map (mapRingHom R.aux_sym_10811)) (sp P)) :
    AuxNs6688 (auxDef_2065 s) (auxDef_13601 s) (G.map (mapRingHom (algebraMap R.algHomComapDef_15 k))) P := by
  have hc0 := hc.aux_sym_356
  have h0 : R.valuationDef (s 0) = 1 := R.aux_iff_lem_649.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.aux_eq_lem_11679 (hW 1) h0
  obtain ⟨h_step_4077, hyr⟩ := R.aux_eq_lem_11679 (hW 2) h0
  have h_step_18875 : auxDef_2065 s ∈ R.W := hxW
  have h_step_29099 : auxDef_13601 s ∈ R.W := h_step_4077
  have h_step_17871 : R.aux_sym_269 (auxDef_2065 s) = auxDef_2065 fun i => R.aux_sym_269 (s i) := hxr
  have h_step_11156 : R.aux_sym_269 (auxDef_13601 s) = auxDef_13601 fun i => R.aux_sym_269 (s i) := hyr
  have h_step_36638 : (G.map (mapRingHom R.aux_sym_10811)).natDegree =
      (G.map (mapRingHom (algebraMap R.algHomComapDef_15 k))).natDegree := by
    have h1 := hc.poly_eq_lem_2
    rw [aux_eq_lem_97] at h1
    exact_mod_cast h1.trans hG.poly_eq_lem_2.symm
  have aux_sym_2511 := R.mem_of_poly_lem_5 h_step_18875 h_step_29099 (derivative G)
  have hres : R.aux_sym_269 (polyDef_216 s (G.map (mapRingHom (algebraMap R.algHomComapDef_15 k)))) =
      polyDef_216 (fun i => R.aux_sym_269 (s i)) (G.map (mapRingHom R.aux_sym_10811)) := by
    unfold polyDef_216
    rw [derivative_map, alg_hom_of_poly_lem_10, R.aux_eq_lem_5377 (pow_mem (hW 0) _) aux_sym_2511.1, R.aux_eq_lem_15916,
      aux_sym_2511.2, derivative_map, h_step_36638, h_step_17871, h_step_11156]
  rw [← hG.poly_iff_lem_4]
  rw [← hc.poly_iff_lem_4] at hP
  refine aux_sym_2720.aux_lem_15636 hG.poly_mem_lem_16 ?_
  rw [hres, Finsupp.mapDomain_smul, ← h_step_36638]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem AuxNs2483.poly_alg_hom_eq_lem_15 [CharZero k] (aux_sym_2720 : R.AuxNs2483 sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ aux_sym_2217 A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {aux_sym_10304 : aux_sym_1352[X][Y]}
    (hc : AuxNs5568 (A.mapDomain sp) (fun i => R.aux_sym_269 (algebraMap K L (s i))) aux_sym_10304) :
    ∃ G : F[X][Y], AuxNs5568 A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.auxDef_8635 (algebraMap F k ((G.coeff j).coeff i)) = (aux_sym_10304.coeff j).coeff i) ∧
      (R.AuxNs564 (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.AuxNs456 (algebraMap K L (s 1 / s 0)) ∧
      R.valuationDef (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, h_step_4260, hprim, aux_sym_6589⟩ := aux_sym_2720.poly_alg_hom_eq_lem_22 hs hW hc
  obtain ⟨-, h_step_4077, -, -, hfr⟩ := aux_sym_2720.finrank_eq_lem_45 hs hW hc.toAuxStruct170
  obtain ⟨aux_sym_2949, h_step_36882⟩ : ∃ aux_sym_2949, G.map (mapRingHom (algebraMap R.algHomComapDef_15 k)) = aux_sym_2949 := ⟨_, rfl⟩
  rw [h_step_36882] at hG
  have hx : algebraMap K L (s 1 / s 0) = auxDef_2065 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = auxDef_13601 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have h_step_16576 : aux_sym_2949.Monic := hG.aux_sym_3472.monic
  have aux_sym_7039 : AuxNs2547 (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) aux_sym_2949 := by
    rw [hx, hy]
    exact hG.aux_sym_3472
  have h_step_28823 : R.AuxNs564 (algebraMap K L (s 1 / s 0))
      fun j : Fin aux_sym_2949.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.aux_sym_3472.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := h_step_28823.poly_alg_hom_eq_lem_23 F (poly_lt_lem_18 h_step_16576)
    (f := (s 2 / s 0) ^ aux_sym_2949.natDegree)
    (by rw [map_sub, aux_sym_7039.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ aux_sym_2949.natDegree - q₀).map (mapRingHom (algebraMap F k)) = aux_sym_2949 := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have aux_sym_8921 : (X ^ aux_sym_2949.natDegree - q₀).natDegree = aux_sym_2949.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have h_step_36023 : ∀ j i, algebraMap F k (((X ^ aux_sym_2949.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans h_step_36882.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ aux_sym_2949.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ h_step_4077, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, h_step_36023]
    exact ((G.coeff j).coeff i).2
  · rw [h_step_36023, aux_eq_lem_3715, ← h_step_4260]
    simp only [coeff_map, coe_mapRingHom]
  · rw [aux_sym_8921]
    exact h_step_28823
  · rw [alg_hom_eq_of_poly_lem_7, hx, hy, ← alg_hom_of_poly_lem_10 (B := k), ← derivative_map, hG₀, ← h_step_36882,
      derivative_map, alg_hom_of_poly_lem_10]
    exact aux_sym_6589

end AuxNs353

end aux_sym_5167.aux_sym_3096
