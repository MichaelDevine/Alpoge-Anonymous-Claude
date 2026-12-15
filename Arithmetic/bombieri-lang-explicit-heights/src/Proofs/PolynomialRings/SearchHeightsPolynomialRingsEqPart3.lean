import Proofs.ArtinGalois.PolynomialRingsNs124SubmoduleLe186

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting

namespace PolynomialRingsNs124

theorem polynomial_rings_eq_lem_4956 {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : j < k) :
    (List.ofFn F).getD j d = F ⟨j, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem polynomial_rings_eq_lem_4936 {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : k ≤ j) :
    (List.ofFn F).getD j d = d := by
  simp [List.getD_eq_getElem?_getD, not_lt.mpr h]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem mvpoly_poly_abs_eq_lem_28 : (fun l => (List.ofFn (schemesCurvesDef_850 N η T)).getD l 0) = core_arithmetic_eq_lem_25240 N η T := by
  funext l
  rcases lt_or_ge l T.length with h | h
  · rw [polynomial_rings_eq_lem_4956 _ _ h, artin_galois_eq_lem_5554 N η T h]
  · rw [polynomial_rings_eq_lem_4936 _ _ h, core_arithmetic_eq_lem_25240, polynomial_rings_eq_zero_lem_136 _ _ h]

theorem mvpoly_poly_exists_lem_72 {σ : Type} (v : σ → matrixLinearDef_1236 N η) (P : MvPolynomial σ ℤ) :
    ((aeval v P : matrixLinearDef_1236 N η) : ℂ) = aeval (fun k => (v k : ℂ)) P :=
  polynomial_rings_eq_of_mvpoly_poly_lem_142 (matrixLinearDef_1236 N η).val.toRingHom v P

end PolynomialRingsNs124

open PolynomialRingsNs124 in
theorem polynomial_rings_eq_lem_5040 : PolynomialRingsNs124 := by
  intro val_fld_4704 h_step_hyp_40508 val_fld_1900 N T Q η h_ne_zero_hyp_318 hT hgen hQ h_step_hyp_46490
  have hB := polynomial_rings_prop_lem_1000 val_fld_4704 hT hgen hQ
  obtain ⟨⟨δ, hδ⟩, h_ideal_norm_ideal_le_hyp_20⟩ := h_step_hyp_40508 (matrixLinearDef_1236 N η) T.length (schemesCurvesDef_850 N η T) hB
  obtain ⟨M, m, x, f, hx0, hxb, hη, hind, h_mem_hyp_2074⟩ := val_fld_1900 (matrixLinearDef_1236 N η) T.length N δ
    (fun i : Fin N => IsArtinGaloisLtPred4 N η i) (List.length_pos_iff.mpr h_ne_zero_hyp_318) (artin_galois_eq_lem_7776 N η) h_step_hyp_46490
  have h_subset_hyp_210 : IsTranscendenceBasis ℚ fun i : Fin T.length => f i.succ / f 0 :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge
  have h_eq_hyp_3302 := (h_step_hyp_40508 (matrixLinearDef_1236 N η) T.length _ h_subset_hyp_210).2
  obtain ⟨D, hD, hP⟩ := CoreArithmeticStruct82 val_fld_4704 hT hQ x
  choose P hP using hP
  obtain ⟨Dc, h_step_hyp_3686⟩ := core_arithmetic_iff_lem_4 val_fld_4704 D
  choose CoreArithmeticNs3006 hPc using fun j => core_arithmetic_iff_lem_4 val_fld_4704 (P j)
  choose sumDef_212 h_closed_hyp_24 using fun j => h_ideal_norm_ideal_le_hyp_20 (x j)
  simp only [mvpoly_poly_abs_eq_lem_28] at h_closed_hyp_24
  choose CoreArithmeticNs286 h_le_hyp_12520 using fun l => h_eq_hyp_3302 (schemesCurvesDef_850 N η T l)
  have htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← artin_galois_eq_lem_7776 N η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hη i with h | ⟨j, h⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  choose A B hAB using fun i => mvpoly_poly_exists_lem_32 x (htop ▸ IntermediateField.mem_top (x := f i))
  choose MatrixLinearNs2194 h_step_hyp_34548 using fun i => core_arithmetic_iff_lem_4 val_fld_4704 (rename Fin.val (A i))
  choose MatrixLinearNs2072 hBc using fun i => core_arithmetic_iff_lem_4 val_fld_4704 (rename Fin.val (B i))
  choose e U hU using fun i b => submodule_le_lem_186 (fun j => x j / x b) _ (h_mem_hyp_2074 i b)
  choose Uc hUc using fun i b I => core_arithmetic_iff_lem_4 val_fld_4704 (rename Fin.val (U i b I))
  obtain ⟨c, hc⟩ : ∃ c : ArtinGaloisNs2698, c = (Dc, List.ofFn CoreArithmeticNs3006, List.ofFn sumDef_212, m, List.ofFn (fun i => (MatrixLinearNs2194 i, MatrixLinearNs2072 i)),
      List.ofFn CoreArithmeticNs286, List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
        (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ)))) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hc1 : c.1 = Dc := by rw [hc]
  have norm_le_lem_26 : c.2.1 = List.ofFn CoreArithmeticNs3006 := by rw [hc]
  have hc3 : c.2.2.1 = List.ofFn sumDef_212 := by rw [hc]
  have h_eq_hyp_1426 : c.2.2.2.1 = m := by rw [hc]
  have h_eq_hyp_3754 : c.2.2.2.2.1 = List.ofFn (fun i => (MatrixLinearNs2194 i, MatrixLinearNs2072 i)) := by rw [hc]
  have h_step_hyp_53056 : c.2.2.2.2.2.1 = List.ofFn CoreArithmeticNs286 := by rw [hc]
  have h_le_hyp_11080 : c.2.2.2.2.2.2 = List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
      (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ))) := by rw [hc]
  have h_mem_hyp_3572 : (fun k => (core_arithmetic_eq_lem_25240 N η T k : ℂ)) = IsCoreArithmeticExistsPred22 T η := funext (abs_eq_lem_1266 N η T hT)
  have h_step_hyp_46538 : c.1.val (IsCoreArithmeticExistsPred22 T η) = (aeval (core_arithmetic_eq_lem_25240 N η T) D : ℂ) := by
    rw [hc1, h_step_hyp_3686, mvpoly_poly_exists_lem_72, h_mem_hyp_3572]
  have h_step_hyp_34500 : computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T η)) (IsCoreArithmeticExistsPred22 (List.range N) η) =
      fun k => ((computable_eq_lem_6 (aeval (core_arithmetic_eq_lem_25240 N η T) D)⁻¹ (IsArtinGaloisLtPred4 N η) k : matrixLinearDef_1236 N η) : ℂ) := by
    funext k
    cases k with
    | zero => simp [h_step_hyp_46538]
    | succ k => exact (congrFun (abs_eq_lem_618 N η) k).symm
  have h_step_hyp_46074 : ∀ j : Fin (M + 1), c.artinGaloisDef_50 N T η j = x j := by
    intro j
    rw [ArtinGaloisNs2698.artinGaloisDef_50, h_step_hyp_34500, norm_le_lem_26, polynomial_rings_eq_lem_4956 _ _ j.2, hPc, ← mvpoly_poly_exists_lem_72, hP]
  have h_step_hyp_24246 : ∀ j : Fin (M + 1),
      computable_eq_lem_6 (c.artinGaloisDef_50 N T η j) (IsCoreArithmeticExistsPred22 T η) = fun k => ((computable_eq_lem_6 (x j) (core_arithmetic_eq_lem_25240 N η T) k : matrixLinearDef_1236 N η) : ℂ) := by
    intro j
    funext k
    cases k with
    | zero => exact h_step_hyp_46074 j
    | succ k => exact (abs_eq_lem_1266 N η T hT k).symm
  have h_step_hyp_49996 : ∀ (l : Fin T.length) (j : Fin (M + 1)), c.MatrixLinearNs108 N T η l j = (δ l (x j) : ℂ) := by
    intro l j
    have h0 : aeval (computable_eq_lem_6 (x j) (core_arithmetic_eq_lem_25240 N η T)) ((sumDef_212 j).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 := by
      rw [← (val_fld_4704 (sumDef_212 j) []).2.2.2.2.2.1]
      exact (h_closed_hyp_24 j).1
    have h1 : aeval (computable_eq_lem_6 (x j) (core_arithmetic_eq_lem_25240 N η T)) (pderiv 0 ((sumDef_212 j).val (X : ℕ → MvPolynomial ℕ ℤ))) ≠ 0 := by
      rw [← mvpoly_poly_deriv_eq_lem_174 val_fld_4704]
      exact (h_closed_hyp_24 j).2
    have diff_deriv_eq_lem_12 := deriv_eq_of_mvpoly_poly_lem_18 (δ l) (core_arithmetic_eq_lem_25240 N η T) T.length l l.2
      (fun k hk => by rw [core_arithmetic_eq_lem_25240, polynomial_rings_eq_zero_lem_136 _ _ hk])
      (fun k hk => by rw [artin_galois_eq_lem_5554 N η T hk, hδ]; simp [Fin.ext_iff]) _ (x j) h0
    have zmodDef_48 : δ l (x j) = -aeval (computable_eq_lem_6 (x j) (core_arithmetic_eq_lem_25240 N η T)) (pderiv ((l : ℕ) + 1) ((sumDef_212 j).val (X : ℕ → MvPolynomial ℕ ℤ))) /
        aeval (computable_eq_lem_6 (x j) (core_arithmetic_eq_lem_25240 N η T)) (pderiv 0 ((sumDef_212 j).val (X : ℕ → MvPolynomial ℕ ℤ))) := by
      field_simp
      linear_combination diff_deriv_eq_lem_12
    rw [ArtinGaloisNs2698.MatrixLinearNs108, hc3, polynomial_rings_eq_lem_4956 _ _ j.2, h_step_hyp_24246 j, ← schemes_curves_eq_lem_28, ← schemes_curves_eq_lem_28, mvpoly_poly_deriv_eq_lem_174 val_fld_4704,
      mvpoly_poly_deriv_eq_lem_174 val_fld_4704, zmodDef_48]
    push_cast
    ring
  have h_step_hyp_22058 : ∀ (b : Fin (M + 1)) (I : Fin T.length → Fin (M + 1)),
      c.mvpolyPolyMvpolyDef N T η b (List.ofFn fun a => (I a : ℕ)) = ((matrixDetDerivDef ⇑δ fun a => x (I a) / x b : matrixLinearDef_1236 N η) : ℂ) := by
    intro b I
    rw [ArtinGaloisNs2698.mvpolyPolyMvpolyDef, matrixDetDerivDef]
    refine Eq.trans ?_ (RingHom.map_det (matrixLinearDef_1236 N η).val.toRingHom _).symm
    congr 1
    ext a l
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [polynomial_rings_eq_lem_4956 _ _ a.2, h_step_hyp_49996 l (I a), h_step_hyp_49996 l b, h_step_hyp_46074 (I a), h_step_hyp_46074 b, Derivation.leibniz_div]
    have hb : (x b : ℂ) ≠ 0 := by exact_mod_cast hxb b
    simp only [smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val]
    push_cast
    field_simp
  have sumDef_264 : ∀ i : Fin (T.length + 1), c.sum_eq_lem_32 N T η i = f i := by
    intro i
    rw [ArtinGaloisNs2698.sum_eq_lem_32, h_eq_hyp_3754, polynomial_rings_eq_lem_4956 _ _ i.2]
    dsimp only
    rw [h_step_hyp_34548, hBc, aeval_rename, aeval_rename,
      show c.artinGaloisDef_50 N T η ∘ Fin.val = fun j : Fin (M + 1) => (x j : ℂ) from funext h_step_hyp_46074,
      ← mvpoly_poly_exists_lem_72, ← mvpoly_poly_exists_lem_72, hAB i]
    norm_cast
  unfold ArtinGaloisNs2698.CoreArithmeticModelNs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_hyp_46538]
    exact_mod_cast hD
  · have := h_step_hyp_46074 0
    simp only [Fin.val_zero] at this
    rw [this, hx0]
    rfl
  · rw [norm_le_lem_26, hc3, List.length_ofFn, List.length_ofFn]
  · intro j hj
    rw [norm_le_lem_26, List.length_ofFn] at hj
    refine ⟨?_, ?_⟩
    · rw [h_step_hyp_46074 ⟨j, hj⟩]
      exact_mod_cast hxb ⟨j, hj⟩
    · unfold MatrixLinearNs602
      rw [hc3, polynomial_rings_eq_lem_4956 _ _ hj, h_step_hyp_24246 ⟨j, hj⟩, ← schemes_curves_eq_lem_28, ← schemes_curves_eq_lem_28]
      exact ⟨by exact_mod_cast (h_closed_hyp_24 _).1, by exact_mod_cast (h_closed_hyp_24 _).2⟩
  · intro i hi
    rcases hη ⟨i, hi⟩ with h | ⟨j, h⟩
    · left
      rw [← artin_galois_eq_zero_lem_740 N η hi, h]
      rfl
    · right
      refine ⟨j, by rw [norm_le_lem_26, List.length_ofFn]; exact j.2, ?_⟩
      rw [h_step_hyp_46074 j, ← artin_galois_eq_zero_lem_740 N η hi, h]
  · intro l hl
    unfold MatrixLinearNs602
    have key : computable_eq_lem_6 (IsCoreArithmeticExistsPred22 T η l) (IsCoreArithmeticExistsPred22 (List.range T.length) fun i => c.sum_eq_lem_32 N T η (i + 1) / c.sum_eq_lem_32 N T η 0) =
        fun k => ((computable_eq_lem_6 (schemesCurvesDef_850 N η T ⟨l, hl⟩) (fun k => (List.ofFn fun i : Fin T.length => f i.succ / f 0).getD k 0) k :
          matrixLinearDef_1236 N η) : ℂ) := by
      funext k
      cases k with
      | zero =>
        rw [polynomial_rings_eq_lem_34, polynomial_rings_eq_lem_34, ← artin_galois_eq_lem_5554 N η T hl, abs_eq_lem_1266 N η T hT]
      | succ k =>
        rw [polynomial_rings_lt_lem, polynomial_rings_lt_lem]
        rcases lt_or_ge k T.length with hk | hk
        · have h0 : c.sum_eq_lem_32 N T η 0 = f 0 := sumDef_264 0
          rw [polynomial_rings_lt_lem_208 _ _ hk, polynomial_rings_eq_lem_4956 _ _ hk, sumDef_264 ⟨k + 1, by omega⟩, h0]
          push_cast
          rfl
        · rw [polynomial_rings_eq_zero_lem_136 _ _ (by simpa using hk), polynomial_rings_eq_lem_4936 _ _ (by simpa using hk)]
          rfl
    rw [h_step_hyp_53056, polynomial_rings_eq_lem_4956 _ _ hl, key, ← schemes_curves_eq_lem_28, ← schemes_curves_eq_lem_28]
    exact ⟨by exact_mod_cast (h_le_hyp_12520 _).1, by exact_mod_cast (h_le_hyp_12520 _).2⟩
  · intro i hi b hb
    rw [norm_le_lem_26, List.length_ofFn] at hb
    dsimp only
    rw [h_le_hyp_11080, polynomial_rings_eq_lem_4956 _ _ hi, polynomial_rings_eq_lem_4956 _ _ hb]
    dsimp only
    rw [h_eq_hyp_1426, List.map_map, Finset.sum_map_toList, sumDef_264 ⟨i, hi⟩]
    have hU' := congrArg (fun z : matrixLinearDef_1236 N η => (z : ℂ)) (hU ⟨i, hi⟩ ⟨b, hb⟩)
    push_cast at hU'
    rw [hU']
    refine Finset.sum_congr rfl fun I _ => ?_
    have h_eq_hyp_4880 : (fun j => c.artinGaloisDef_50 N T η j / c.artinGaloisDef_50 N T η b) ∘ Fin.val =
        fun j : Fin (M + 1) => ((x j / x ⟨b, hb⟩ : matrixLinearDef_1236 N η) : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      rw [h_step_hyp_46074 j, h_step_hyp_46074 ⟨b, hb⟩]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hUc, aeval_rename, h_eq_hyp_4880, ← mvpoly_poly_exists_lem_72, artin_galois_prop_of_prod_lem_2]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [polynomial_rings_eq_lem_4956 _ _ k.2, h_step_hyp_22058 ⟨b, hb⟩]

end Arithmetic2.SearchHeights
