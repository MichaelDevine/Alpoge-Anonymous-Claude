import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

namespace MatrixLinearNs2058

private noncomputable def matrixLinearDef_528 (P : Place k F) (n : ℤ) (α : Place k F → F) : k :=
  P.val (P.polynomial_rings_exists_lem_18 ^ n * α P)

private noncomputable def IsMatrixLinearIffPred52 (P : Place k F) (n : ℤ) : Place k F → F :=
  fun Q => if Q = P then P.polynomial_rings_exists_lem_18 ^ n else 0

private theorem matrix_linear_prop_lem_1778 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {E : SchemesCurvesNs8 k F}
    {α : Place k F → F} : α ∈ submoduleDef_54 E ↔ ∀ P : Place k F, P.suppSumProdDef (-(E P)) (α P) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact P.matrix_linear_le_lem_2294 _
    | add x y _ _ hx hy => intro P; exact hA k F P _ _ _ (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      have h := P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) (hx P)
      simp only [zero_add] at h
      simpa only [Pi.smul_apply, Algebra.smul_def] using h
  · intro h
    exact Submodule.subset_span h

private theorem submodule_iff_lem_8 {D E : SchemesCurvesNs8 k F} (h : D ≤ E) : submoduleDef_54 D ≤ submoduleDef_54 E :=
  Submodule.span_mono fun _ hα P => P.sum_mem_lem_1812 (neg_le_neg (h P)) (hα P)

omit [MatrixLinearNs232 k F] in
private theorem submodule_eq_lem_122 {g : Place k F → F} : g ∈ prod_eq_lem_8 k F ↔ ∃ f : F, g = fun _ => f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem matrix_linear_iff_lem_174 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    {E : SchemesCurvesNs8 k F} {f : F} : f ∈ matrixDef_200 k E ↔ (fun _ : Place k F => f) ∈ submoduleDef_54 E := by
  rw [hI k F, matrix_linear_prop_lem_1778 hM hA hC]

private theorem matrix_linear_iff_lem_92 (hM : ArtinGaloisStruct316) (hP : ArtinGaloisStruct334) (P : Place k F)
    {m n : ℤ} {x : F} : P.suppSumProdDef m (P.polynomial_rings_exists_lem_18 ^ n * x) ↔ P.suppSumProdDef (m - n) x := by
  by_cases hx : x = 0
  · simp [hx, Place.suppSumProdDef]
  have ht := P.matrix_linear_ne_zero_lem_230 hP
  have coeff_ne_zero_of_val_lem : P.polynomial_rings_exists_lem_18 ^ n * x ≠ 0 := mul_ne_zero (zpow_ne_zero n ht) hx
  rw [P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem, P.matrix_linear_iff_lem_570 hx, hM k F P _ _ (zpow_ne_zero n ht) hx, P.artin_galois_eq_zero_lem_668 hM ht,
    P.matrix_linear_exists_lem_1188 hP]
  omega

private theorem matrix_linear_eq_lem_8314 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298)
    (P : Place k F) {x y : F} (hx : P.suppSumProdDef 0 x) (hy : P.suppSumProdDef 0 y) (c : k) :
    P.val (x - algebraMap k F c * y) = P.val x - c * P.val y := by
  apply P.matrix_linear_eq_lem_226 hM hA hC hV
  have h : x - algebraMap k F c * y - algebraMap k F (P.val x - c * P.val y) =
      (x - algebraMap k F (P.val x)) - algebraMap k F c * (y - algebraMap k F (P.val y)) := by
    rw [map_sub, map_mul]
    ring
  rw [h]
  refine P.matrix_linear_eq_lem_4472 hM hA (P.matrix_linear_prop_lem_254 hV hx) ?_
  simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) (P.matrix_linear_prop_lem_254 hV hy)

private theorem matrix_linear_iff_lem_4 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298)
    (P : Place k F) {y : F} (hy : P.suppSumProdDef 0 y) : P.val y = 0 ↔ P.suppSumProdDef 1 y := by
  constructor
  · intro h
    simpa [h] using P.matrix_linear_prop_lem_254 hV hy
  · intro h
    exact P.matrix_linear_eq_lem_226 hM hA hC hV (by simpa using h)

private theorem matrix_linear_eq_lem_4292 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hP : ArtinGaloisStruct334)
    (hV : ArtinGaloisStruct298) {E : SchemesCurvesNs8 k F} (P : Place k F) {a b : Place k F → F} (ha : a ∈ submoduleDef_54 E)
    (hb : b ∈ submoduleDef_54 E) (c : k) :
    matrixLinearDef_528 P (E P) (a - c • b) = matrixLinearDef_528 P (E P) a - c * matrixLinearDef_528 P (E P) b := by
  rw [matrix_linear_prop_lem_1778 hM hA hC] at ha hb
  have h0 : ∀ β : Place k F → F, (∀ Q : Place k F, Q.suppSumProdDef (-(E Q)) (β Q)) →
      P.suppSumProdDef 0 (P.polynomial_rings_exists_lem_18 ^ (E P) * β P) := fun β hβ => by
    rw [matrix_linear_iff_lem_92 hM hP]
    simpa using hβ P
  unfold matrixLinearDef_528
  have h : P.polynomial_rings_exists_lem_18 ^ (E P) * (a - c • b) P =
      P.polynomial_rings_exists_lem_18 ^ (E P) * a P - algebraMap k F c * (P.polynomial_rings_exists_lem_18 ^ (E P) * b P) := by
    rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
    ring
  rw [h, matrix_linear_eq_lem_8314 hM hA hC hV P (h0 a ha) (h0 b hb)]

private theorem matrix_linear_iff_lem_62 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hP : ArtinGaloisStruct334) (hV : ArtinGaloisStruct298) {A C : SchemesCurvesNs8 k F} {P : Place k F} (h_le_hyp_1434 : C P = A P + 1)
    (h_det_ne_zero_hyp_2 : ∀ Q : Place k F, Q ≠ P → C Q = A Q) {α : Place k F → F} (hα : α ∈ submoduleDef_54 C) :
    α ∈ submoduleDef_54 A ↔ matrixLinearDef_528 P (C P) α = 0 := by
  rw [matrix_linear_prop_lem_1778 hM hA hC] at hα ⊢
  have h0 : P.suppSumProdDef 0 (P.polynomial_rings_exists_lem_18 ^ (C P) * α P) := by
    rw [matrix_linear_iff_lem_92 hM hP]
    simpa using hα P
  unfold matrixLinearDef_528
  rw [matrix_linear_iff_lem_4 hM hA hC hV P h0, matrix_linear_iff_lem_92 hM hP, h_le_hyp_1434,
    show (1 : ℤ) - (A P + 1) = -(A P) by ring]
  constructor
  · intro h
    exact h P
  · intro h Q
    by_cases hQ : Q = P
    · rw [hQ]
      exact h
    · rw [← h_det_ne_zero_hyp_2 Q hQ]
      exact hα Q

private theorem core_arithmetic_le_lem_6106 (h_step_hyp_57816 : ArtinGaloisStruct182) (hSt : FinrankStruct48) (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316)
    (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hP : ArtinGaloisStruct334) (hV : ArtinGaloisStruct298) (A C : SchemesCurvesNs8 k F)
    (P : Place k F) (hCs : C = A + Finsupp.single P 1) (hfin : FiniteDimensional k (mvpolyPolyDef_588 k A)) :
    FiniteDimensional k (mvpolyPolyDef_588 k C) ∧ (finrankDef_8 k A : ℤ) - finrankDef_8 k C =
      1 - ((Module.finrank k (matrixDef_200 k C) : ℤ) - Module.finrank k (matrixDef_200 k A)) := by
  have h_le_hyp_1434 : C P = A P + 1 := by simp [hCs]
  have h_det_ne_zero_hyp_2 : ∀ Q : Place k F, Q ≠ P → C Q = A Q := fun Q hQ => by
    simp [hCs, Ne.symm hQ]
  have hAC : A ≤ C := Finsupp.le_def.mpr fun Q => by
    by_cases hQ : Q = P
    · rw [hQ, h_le_hyp_1434]
      omega
    · rw [h_det_ne_zero_hyp_2 Q hQ]
  have IsPolyCoeffNatDegLePred6 : (C - A).deg_ne_lem = 1 := by
    simp [hCs, SchemesCurvesNs8.deg_ne_lem]
  have core_arithmetic_exists_lem_630 := hSt k F A C hAC
  rw [IsPolyCoeffNatDegLePred6] at core_arithmetic_exists_lem_630
  have := h_step_hyp_57816 k F A
  have := h_step_hyp_57816 k F C
  have h_finrank_le_hyp_46 : matrixDef_200 k A ≤ matrixDef_200 k C := artin_galois_le_lem_3462 hI hAC
  have hmono := Submodule.finrank_mono h_finrank_le_hyp_46
  have hsup : submoduleDef_54 A ⊔ prod_eq_lem_8 k F ≤ submoduleDef_54 C ⊔ prod_eq_lem_8 k F := sup_le_sup_right (submodule_iff_lem_8 hAC) _
  unfold finrankDef_8
  by_cases h_mem_hyp_3830 : matrixDef_200 k C ≤ matrixDef_200 k A
  ·
    have h_scheme_hyp_4 : matrixDef_200 k C = matrixDef_200 k A := le_antisymm h_mem_hyp_3830 h_finrank_le_hyp_46
    have heC : IsMatrixLinearIffPred52 P (-(C P)) ∈ submoduleDef_54 C := by
      rw [matrix_linear_prop_lem_1778 hM hA hC]
      intro Q
      by_cases hQ : Q = P
      · rw [hQ]
        simp only [IsMatrixLinearIffPred52, ↓reduceIte]
        refine Or.inr ?_
        rw [P.artin_galois_eq_zero_lem_668 hM (P.matrix_linear_ne_zero_lem_230 hP), P.matrix_linear_exists_lem_1188 hP, mul_one]
      · simp only [IsMatrixLinearIffPred52, hQ, ↓reduceIte]
        exact Q.matrix_linear_le_lem_2294 _
    have h_step_hyp_8322 : matrixLinearDef_528 P (C P) (IsMatrixLinearIffPred52 P (-(C P))) = 1 := by
      simp only [matrixLinearDef_528, IsMatrixLinearIffPred52, ↓reduceIte]
      rw [← zpow_add₀ (P.matrix_linear_ne_zero_lem_230 hP), add_neg_cancel, zpow_zero]
      simpa using P.val_iff_lem_102 hM hA hC hV (1 : k)
    have h_step_hyp_4964 : IsMatrixLinearIffPred52 P (-(C P)) ∈ submoduleDef_68 k F := by
      apply Submodule.subset_span
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      rw [Set.mem_singleton_iff]
      by_contra coeff_ne_zero_of_val_lem
      apply hQ
      simp only [IsMatrixLinearIffPred52, coeff_ne_zero_of_val_lem, ↓reduceIte]
      exact Q.matrix_linear_le_lem_2294 0
    set matrix_linear_exists_lem_1118 := Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 A ⊔ prod_eq_lem_8 k F) with hSA
    set CurveReduction := Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 C ⊔ prod_eq_lem_8 k F) with hSC
    have hS : matrix_linear_exists_lem_1118 ≤ CurveReduction := Submodule.comap_mono hsup
    let e : submoduleDef_68 k F := ⟨IsMatrixLinearIffPred52 P (-(C P)), h_step_hyp_4964⟩
    have h_mem_hyp_1396 : e ∈ CurveReduction := by
      rw [hSC, Submodule.mem_comap]
      exact Submodule.mem_sup_left heC
    have h_step_hyp_524 : e ∉ matrix_linear_exists_lem_1118 := by
      intro h
      rw [hSA, Submodule.mem_comap, Submodule.mem_sup] at h
      obtain ⟨a, ha, g, hg, h_le_hyp_8424⟩ := h
      obtain ⟨f, rfl⟩ := submodule_eq_lem_122.mp hg
      have h_step_hyp_55586 : IsMatrixLinearIffPred52 P (-(C P)) = a + fun _ => f := h_le_hyp_8424.symm
      have hfC : (fun _ : Place k F => f) ∈ submoduleDef_54 C := by
        have h' : (fun _ : Place k F => f) = IsMatrixLinearIffPred52 P (-(C P)) - a := by
          rw [h_step_hyp_55586]
          abel
        rw [h']
        exact sub_mem heC (submodule_iff_lem_8 hAC ha)
      have hfA : (fun _ : Place k F => f) ∈ submoduleDef_54 A :=
        (matrix_linear_iff_lem_174 hI hM hA hC).mp (h_mem_hyp_3830 ((matrix_linear_iff_lem_174 hI hM hA hC).mpr hfC))
      have h_step_hyp_44916 : IsMatrixLinearIffPred52 P (-(C P)) ∈ submoduleDef_54 A := by
        rw [h_step_hyp_55586]
        exact add_mem ha hfA
      have h0 := (matrix_linear_iff_lem_62 hM hA hC hP hV h_le_hyp_1434 h_det_ne_zero_hyp_2 heC).mp h_step_hyp_44916
      rw [h_step_hyp_8322] at h0
      exact one_ne_zero h0
    have hK : CurveReduction.map matrix_linear_exists_lem_1118.mkQ = k ∙ matrix_linear_exists_lem_1118.mkQ e := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        simp only [SetLike.mem_coe, hSC, Submodule.mem_comap, Submodule.mem_sup] at hx
        obtain ⟨a, ha, g, hg, h_le_hyp_8424⟩ := hx
        rw [Submodule.mem_span_singleton]
        refine ⟨matrixLinearDef_528 P (C P) a, (sub_eq_zero.mp ?_).symm⟩
        rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hSA,
          Submodule.mem_comap, Submodule.mem_sup]
        refine ⟨a - matrixLinearDef_528 P (C P) a • IsMatrixLinearIffPred52 P (-(C P)), ?_, g, hg, ?_⟩
        · rw [matrix_linear_iff_lem_62 hM hA hC hP hV h_le_hyp_1434 h_det_ne_zero_hyp_2 (sub_mem ha (Submodule.smul_mem _ _ heC)),
            matrix_linear_eq_lem_4292 hM hA hC hP hV P ha heC, h_step_hyp_8322, mul_one, sub_self]
        · simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, e]
          rw [show (x : Place k F → F) = a + g from h_le_hyp_8424.symm]
          abel
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨e, h_mem_hyp_1396, rfl⟩
    have coeff_ne_zero_of_val_lem : matrix_linear_exists_lem_1118.mkQ e ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact h_step_hyp_524
    have hK1 : Module.finrank k (CurveReduction.map matrix_linear_exists_lem_1118.mkQ) = 1 := by
      rw [hK]
      exact finrank_span_singleton coeff_ne_zero_of_val_lem
    let eqv := Submodule.quotientQuotientEquivQuotient matrix_linear_exists_lem_1118 CurveReduction hS
    have : FiniteDimensional k (mvpolyPolyDef_588 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h1 := Submodule.finrank_quotient_add_finrank (CurveReduction.map matrix_linear_exists_lem_1118.mkQ)
    rw [LinearEquiv.finrank_eq eqv, hK1] at h1
    rw [h_scheme_hyp_4]
    change ((Module.finrank k (submoduleDef_68 k F ⧸ matrix_linear_exists_lem_1118) : ℕ) : ℤ) - Module.finrank k (submoduleDef_68 k F ⧸ CurveReduction) = _
    omega
  ·
    obtain ⟨f, hfC, hfA⟩ := SetLike.not_le_iff_exists.mp h_mem_hyp_3830
    have hlt : Module.finrank k (matrixDef_200 k A) < Module.finrank k (matrixDef_200 k C) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h_finrank_le_hyp_46 fun h => hfA (h ▸ hfC))
    have hb := (matrix_linear_iff_lem_174 hI hM hA hC).mp hfC
    have h_mvpoly_poly_mem_hyp_4 : (fun _ : Place k F => f) ∉ submoduleDef_54 A := fun h => hfA ((matrix_linear_iff_lem_174 hI hM hA hC).mpr h)
    have h_step_hyp_20040 : matrixLinearDef_528 P (C P) (fun _ : Place k F => f) ≠ 0 := fun h =>
      h_mvpoly_poly_mem_hyp_4 ((matrix_linear_iff_lem_62 hM hA hC hP hV h_le_hyp_1434 h_det_ne_zero_hyp_2 hb).mpr h)
    have heq : Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 A ⊔ prod_eq_lem_8 k F) =
        Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 C ⊔ prod_eq_lem_8 k F) := by
      refine le_antisymm (Submodule.comap_mono hsup) fun x hx => ?_
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, g, hg, h_le_hyp_8424⟩ := hx
      set r := matrixLinearDef_528 P (C P) a / matrixLinearDef_528 P (C P) (fun _ : Place k F => f)
      refine ⟨a - r • (fun _ : Place k F => f), ?_, r • (fun _ : Place k F => f) + g, ?_, ?_⟩
      · rw [matrix_linear_iff_lem_62 hM hA hC hP hV h_le_hyp_1434 h_det_ne_zero_hyp_2 (sub_mem ha (Submodule.smul_mem _ _ hb)),
          matrix_linear_eq_lem_4292 hM hA hC hP hV P ha hb, div_mul_cancel₀ _ h_step_hyp_20040, sub_self]
      · exact add_mem (Submodule.smul_mem _ _ (submodule_eq_lem_122.mpr ⟨f, rfl⟩)) hg
      · rw [← h_le_hyp_8424]
        abel
    let eqv := Submodule.quotEquivOfEq _ _ heq
    have : FiniteDimensional k (mvpolyPolyDef_588 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h2 : Module.finrank k (mvpolyPolyDef_588 k A) = Module.finrank k (mvpolyPolyDef_588 k C) := eqv.finrank_eq
    omega

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_zero_lem_1134 (D : SchemesCurvesNs8 k F) (h0 : 0 ≤ D) (hd : D.deg_ne_lem = 0) :
    D = 0 := by
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun P _ => h0 P] at hd
  ext P
  by_cases hP : P ∈ D.support
  · exact hd P hP
  · simpa using Finsupp.notMem_support_iff.mp hP

private theorem finrank_le_lem_326 (h_step_hyp_57816 : ArtinGaloisStruct182) (hSt : FinrankStruct48) (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316)
    (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hP : ArtinGaloisStruct334) (hV : ArtinGaloisStruct298) (n : ℕ) :
    ∀ A B : SchemesCurvesNs8 k F, A ≤ B → (B - A).deg_ne_lem = n → FiniteDimensional k (mvpolyPolyDef_588 k A) →
      FiniteDimensional k (mvpolyPolyDef_588 k B) ∧ (finrankDef_8 k A : ℤ) - finrankDef_8 k B =
        (B - A).deg_ne_lem - ((Module.finrank k (matrixDef_200 k B) : ℤ) - Module.finrank k (matrixDef_200 k A)) := by
  induction n with
  | zero =>
    intro A B hAB hd hfin
    have hBA : B - A = 0 :=
      matrix_linear_eq_zero_lem_1134 _ (sub_nonneg.mpr hAB) (by simpa using hd)
    obtain rfl : B = A := sub_eq_zero.mp hBA
    exact ⟨hfin, by simp [SchemesCurvesNs8.deg_ne_lem]⟩
  | succ n ih =>
    intro A B hAB hd hfin
    have coeff_ne_zero_of_val_lem : B - A ≠ 0 := by
      intro h
      rw [h] at hd
      simp [SchemesCurvesNs8.deg_ne_lem] at hd
      omega
    obtain ⟨P, h_ne_hyp_196⟩ : ∃ P, (B - A) P ≠ 0 := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (Finsupp.ext fun Q => not_not.mp fun hQ => h ⟨Q, hQ⟩)
    have hlt : A P < B P := by
      have h1 := hAB P
      have h2 : B P - A P ≠ 0 := by simpa using h_ne_hyp_196
      omega
    set C := A + Finsupp.single P 1 with hCs
    have hCB : C ≤ B := Finsupp.le_def.mpr fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]
        simp [C]
        omega
      · have := hAB Q
        simp [C, Ne.symm hQ, this]
    have IsPolyCoeffNatDegLePred6 : (B - C).deg_ne_lem = n := by
      rw [hCs, sub_add_eq_sub_sub, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, hd]
      simp [SchemesCurvesNs8.deg_ne_lem]
    obtain ⟨hfC, h1⟩ := core_arithmetic_le_lem_6106 h_step_hyp_57816 hSt hI hM hA hC hP hV A C P hCs hfin
    obtain ⟨hfB, h2⟩ := ih C B hCB IsPolyCoeffNatDegLePred6 hfC
    refine ⟨hfB, ?_⟩
    rw [hd]
    rw [IsPolyCoeffNatDegLePred6] at h2
    push_cast
    omega

end MatrixLinearNs2058

theorem matrix_linear_eq_lem_12268 : IsArtinGaloisEqPred1828 := by
  intro _ h_step_hyp_57816 hSt hI hM hA hC _ hP hV k F _ _ _ _ A B hAB hfin
  have hdn : (B - A).deg_ne_lem = ((B - A).deg_ne_lem.toNat : ℤ) := by
    have : 0 ≤ (B - A).deg_ne_lem := by
      unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
      exact Finset.sum_nonneg fun P _ => sub_nonneg.mpr (hAB P)
    omega
  exact MatrixLinearNs2058.finrank_le_lem_326 h_step_hyp_57816 hSt hI hM hA hC hP hV _ A B hAB hdn hfin

end Arithmetic2.CoreArithmeticNs3662
