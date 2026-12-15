import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting in
theorem polynomial_rings_eq_lem_4266 (core_arithmetic_eq_lem_6184 : SchemesCurvesNs258) {K : Type} [Field K] [Algebra ℂ K]
    {X : ArtinGaloisNs80 ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : IsArtinGaloisPropPred76 X P) {r : K} {v v' : ℂ}
    (h : HasValue X r P v) (h' : HasValue X r P v') : v = v' := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_6184 ℂ K X P b hP hb
  obtain ⟨m, rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r v).1 h
  obtain ⟨m', rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r v').1 h'
  rfl

open Arithmetic2.V.SchemeSetting in
theorem polynomial_rings_not_lem_40 (core_arithmetic_eq_lem_6184 : SchemesCurvesNs258) {K : Type} [Field K] [Algebra ℂ K]
    {X : ArtinGaloisNs80 ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : IsArtinGaloisPropPred76 X P) {r : K} {v : ℂ} (hr : r ≠ 0)
    (h0 : HasValue X r P 0) (h1 : HasValue X r⁻¹ P v) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_6184 ℂ K X P b hP hb
  obtain ⟨m, hm⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r 0).1 h0
  obtain ⟨m', hm'⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 _ v).1 h1
  have e : (⟨r, m⟩ : core_arithmetic_eq_lem_236 q) * ⟨r⁻¹, m'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
  have := congrArg ev e
  rw [map_mul, map_one, hm, hm', zero_mul] at this
  exact zero_ne_one this

open Arithmetic2.V.SchemeSetting in
theorem polynomial_rings_prop_lem_1652 (scale : CoreArithmeticNs3364) {K : Type} [Field K] [Algebra ℂ K] {X : ArtinGaloisNs80 ℂ K}
    {r : K} {P : Fin (X.M + 1) → ℂ} {a v : ℂ} (ha : a ≠ 0) (core_arithmetic_eq_lem_15176 : HasValue X r (a⁻¹ • P) v) :
    HasValue X r P v := by
  have := (scale ℂ K X _ a ha).2 r v core_arithmetic_eq_lem_15176
  rwa [smul_inv_smul₀ ha] at this

open Arithmetic2.V.SchemeSetting in
theorem sum_eq_lem_1792 {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    (l : Fin n) : f v l = ∑ a, v a * f (Pi.single a 1) l := by
  have e : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, Finset.sum_apply]

open Arithmetic2.V.SchemeSetting in
theorem closed_abs_prop_lem {K : Type} [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K) :
    IsClosed (insert 0 {P | IsArtinGaloisPropPred76 X P}) := by
  have e : insert 0 {P | IsArtinGaloisPropPred76 X P} = ⋂ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ)
      (_ : G.IsHomogeneous e) (_ : MvPolynomial.aeval X.x G = 0),
        {P | MvPolynomial.eval P G = 0} := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro (rfl | hP) G e hG hx
      · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra h0
        have he : e = 0 := by simpa [eq_comm] using hG h0
        subst he
        have hC : G = MvPolynomial.C (G.coeff 0) := by
          by_cases h_ne_zero_hyp_1506 : G = 0
          · subst h_ne_zero_hyp_1506
            simp
          · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hG.totalDegree h_ne_zero_hyp_1506)
        rw [hC, MvPolynomial.aeval_C] at hx
        exact h0 ((algebraMap ℂ K).injective (by simpa using hx))
      · simpa [MvPolynomial.coe_aeval_eq_eval] using hP.2 G e hG hx
    · intro h
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, fun G e hG hx => by
          simpa [MvPolynomial.coe_aeval_eq_eval] using h G e hG hx⟩
  rw [e]
  exact isClosed_iInter fun G => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval G) continuous_const

open Arithmetic2.V.SchemeSetting in
theorem polynomial_rings_exists_lem_140 (core_arithmetic_eq_lem_6184 : SchemesCurvesNs258) (scale : CoreArithmeticNs3364) (core_arithmetic_eq_lem_4258 : IsArtinGaloisExistsPred468)
    {K : Type} [Field K] [Algebra ℂ K] {X : ArtinGaloisNs80 ℂ K} {p t : ℕ} {c : Fin t → K}
    {y : Fin t → Fin p → K} (matrix_linear_mem_lem_1702 : HasTrdeg ℂ K (p + 1)) (hX : IsArtinGaloisEqPred2 X)
    (hB : MatrixLinearNs102 X c y) {P : Fin (X.M + 1) → ℂ} (hP : IsArtinGaloisPropPred76 X P) :
    ∃ (b : Fin (X.M + 1)) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
      (U : Set (Fin (p + 1) → ℂ)) (W : Set (Fin (X.M + 1) → ℂ))
      (ψ : (Fin (p + 1) → ℂ) → Fin (X.M + 1) → ℂ),
      P b ≠ 0 ∧ IsChart X b D z U W ψ ∧ (P b)⁻¹ • P ∈ W ∧ ∀ w ∈ U,
        (∃ v, HasValue X (combinatorics_graph_lt_lem_2 D c y) (ψ w) v) ∧
          ∀ l, ∃ v, HasValue X (sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  have hb' : ((P b)⁻¹ • P) b = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hP' := (scale ℂ K X P (P b)⁻¹ (inv_ne_zero hb)).1 hP
  obtain ⟨q, ev, hq, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_6184 ℂ K X _ b hP' (by rw [hb']; exact one_ne_zero)
  have val : ∀ r ∈ X.localRing b q, ∃ v, HasValue X r ((P b)⁻¹ • P) v :=
    fun r hr => ⟨_, (matrix_linear_eq_of_mvpoly_poly_lem_12 r _).2 ⟨hr, rfl⟩⟩
  obtain ⟨z, D, hD, hz, hs, hf⟩ := hB b q hq
  obtain ⟨U, W, ψ, hψ, hW, hT⟩ := core_arithmetic_eq_lem_4258 K X (p + 1) b _ D z
    (insert (combinatorics_graph_lt_lem_2 D c y)
      (Finset.univ.image fun l => sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    matrix_linear_mem_lem_1702 hX hP' hb' hD (fun i => val _ (hz i).1)
    (fun i l => val _ ((hz i).2 _ (ideal_prime_mem_lem_18 q (polynomial_rings_mem_lem_478 X b l))))
    (by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact val _ hs
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hr
        exact val _ (hf l))
  exact ⟨b, D, z, U, W, ψ, hb, hψ, hW, fun w hw =>
    ⟨hT _ (Finset.mem_insert_self _ _) w hw, fun l => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))) w hw⟩⟩

theorem abs_eq_lem_1062 : IsCoreArithmeticEqPred290 := by
  intro prop_fld_1966 partition val_fld_3860 core_arithmetic_eq_lem_6184 scale val_fld_3032 core_arithmetic_eq_lem_4258 mvpolyPolyDef_402 transition
    val_fld_3416 overlap K _ _ X p t c y D matrix_linear_mem_lem_1702 hX hB
  classical
  choose matrix_det_ne_zero_of_lin_indep_lem_4 polyDef_4 submoduleDef_176 MatrixLinearNs192 prodDef_86 h_step_hyp_52568 hb hch hW hreg using fun P : {P | IsArtinGaloisPropPred76 X P} =>
    polynomial_rings_exists_lem_140 core_arithmetic_eq_lem_6184 scale core_arithmetic_eq_lem_4258 matrix_linear_mem_lem_1702 hX hB P.2
  obtain ⟨r, s, χ, hsum, hχ⟩ := partition (X.M + 1) {P | IsArtinGaloisPropPred76 X P} matrix_det_ne_zero_of_lin_indep_lem_4 prodDef_86
    (closed_abs_prop_lem X) (fun P hP a ha => (scale ℂ K X P a ha).1 hP)
    fun P => ⟨hb P, (hch P).isOpen.2, hW P⟩
  choose C h_log_le_hyp_870 hC h_step_hyp_27480 using fun j => (hχ j).2.2
  have h_not_hyp_46 := fun i j => transition K X (p + 1) (matrix_det_ne_zero_of_lin_indep_lem_4 (s j)) (matrix_det_ne_zero_of_lin_indep_lem_4 (s i)) (polyDef_4 (s j)) (polyDef_4 (s i))
    (submoduleDef_176 (s j)) (submoduleDef_176 (s i)) (MatrixLinearNs192 (s j)) (MatrixLinearNs192 (s i)) (prodDef_86 (s j)) (prodDef_86 (s i)) (h_step_hyp_52568 (s j)) (h_step_hyp_52568 (s i))
    (hch (s j)) (hch (s i))
  choose T hT using fun i j => (h_not_hyp_46 i j).2
  have pt := fun j => (hch (s j)).point
  have inj : ∀ j, ∀ w ∈ MatrixLinearNs192 (s j), ∀ w' ∈ MatrixLinearNs192 (s j), h_step_hyp_52568 (s j) w = h_step_hyp_52568 (s j) w' → w = w' := by
    intro j w hw w' hw' he
    funext l
    refine polynomial_rings_eq_lem_4266 core_arithmetic_eq_lem_6184 (pt j w hw).1 ((hch (s j)).value w hw l) ?_
    rw [he]
    exact (hch (s j)).value w' hw' l
  obtain ⟨V, hV⟩ : ∃ V : Fin r → Fin r → Set (Fin (p + 1) → ℂ), ∀ i j, V i j =
      {w ∈ MatrixLinearNs192 (s j) | h_step_hyp_52568 (s j) w (matrix_det_ne_zero_of_lin_indep_lem_4 (s i)) ≠ 0 ∧
        (h_step_hyp_52568 (s j) w (matrix_det_ne_zero_of_lin_indep_lem_4 (s i)))⁻¹ • h_step_hyp_52568 (s j) w ∈ prodDef_86 (s i)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin (p + 1) → ℂ) → ℂ, ∀ j, ∀ w ∈ MatrixLinearNs192 (s j),
      HasValue X (combinatorics_graph_lt_lem_2 (polyDef_4 (s j)) c y) (h_step_hyp_52568 (s j) w) (h j w) :=
    ⟨fun j w => Classical.epsilon (HasValue X (combinatorics_graph_lt_lem_2 (polyDef_4 (s j)) c y) (h_step_hyp_52568 (s j) w)),
      fun j w hw => Classical.epsilon_spec (hreg (s j) w hw).1⟩
  obtain ⟨matrixMatrixDef_114, hbf⟩ : ∃ matrixMatrixDef_114 : Fin r → Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ, ∀ j l, ∀ w ∈ MatrixLinearNs192 (s j),
      HasValue X (sumDef_586 (polyDef_4 (s j)) c y (submoduleDef_176 (s j) l) * ∏ i ∈ Finset.univ.erase l, submoduleDef_176 (s j) i)
        (h_step_hyp_52568 (s j) w) (matrixMatrixDef_114 j l w) :=
    ⟨fun j l w => Classical.epsilon (HasValue X
        (sumDef_586 (polyDef_4 (s j)) c y (submoduleDef_176 (s j) l) * ∏ i ∈ Finset.univ.erase l, submoduleDef_176 (s j) i) (h_step_hyp_52568 (s j) w)),
      fun j l w hw => Classical.epsilon_spec ((hreg (s j) w hw).2 l)⟩
  have h_mem_hyp_1504 : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w) ∧
      ((∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → ∀ l, ∑ a, matrixMatrixDef_114 j a w / IsAbsNePred a w *
        fderiv ℂ (T i j) w (Pi.single a 1) l =
          (fderiv ℂ (T i j) w).det * (matrixMatrixDef_114 i l (T i j w) / IsAbsNePred l (T i j w))) := by
    intro i j w hw
    rw [hV] at hw
    obtain ⟨h_mem_hyp_2694, coeff_ne_zero_of_val_lem, hmem⟩ := hw
    obtain ⟨hTU, h_step_hyp_1624, -, diff_det_eq_of_matrix_lem_6, hA⟩ := hT i j w h_mem_hyp_2694 coeff_ne_zero_of_val_lem hmem
    have sc : ∀ r v, HasValue X r (h_step_hyp_52568 (s i) (T i j w)) v → HasValue X r (h_step_hyp_52568 (s j) w) v := by
      intro r v core_arithmetic_eq_lem_15176
      refine polynomial_rings_prop_lem_1652 scale coeff_ne_zero_of_val_lem ?_
      rw [← h_step_hyp_1624]
      exact core_arithmetic_eq_lem_15176
    exact overlap K X p t (h_step_hyp_52568 (s j) w) (polyDef_4 (s j)) (polyDef_4 (s i)) (submoduleDef_176 (s j)) (submoduleDef_176 (s i)) c y w (T i j w)
      (fun l => matrixMatrixDef_114 j l w) (fun l => matrixMatrixDef_114 i l (T i j w)) (h j w) (h i (T i j w)) _
      (fun a l => fderiv ℂ (T i j) w (Pi.single a 1) l) (pt j w h_mem_hyp_2694).1 (hch (s j)).dual
      (hch (s i)).dual (fun l => ⟨(hch (s j)).value w h_mem_hyp_2694 l, sc _ _ ((hch (s i)).value _ hTU l),
        hbf j l w h_mem_hyp_2694, sc _ _ (hbf i l _ hTU), fun a => hA a l⟩) (hh j w h_mem_hyp_2694)
      (sc _ _ (hh i _ hTU)) diff_det_eq_of_matrix_lem_6

  have hA : IsAbsExistsPred288 (fun j => MatrixLinearNs192 (s j)) V T (fun k j w => χ k (h_step_hyp_52568 (s j) w)) h matrixMatrixDef_114 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨(hch (s j)).isOpen.1, ?_, ?_⟩
      · rw [hV]
        exact (h_not_hyp_46 i j).1
      · rw [hV]
        exact Set.sep_subset _ _
    · intro i j w hw
      rw [hV] at hw
      obtain ⟨h_mem_hyp_2694, coeff_ne_zero_of_val_lem, hmem⟩ := hw
      obtain ⟨hTU, h_step_hyp_1624, h_step_hyp_26526, -, -⟩ := hT i j w h_mem_hyp_2694 coeff_ne_zero_of_val_lem hmem
      have matrix_linear_exists_lem_288 := pt j w h_mem_hyp_2694
      have linear_recurrence_eq_lem_486 : h_step_hyp_52568 (s i) (T i j w) (matrix_det_ne_zero_of_lin_indep_lem_4 (s j)) ≠ 0 := by
        rw [h_step_hyp_1624, Pi.smul_apply, smul_eq_mul, matrix_linear_exists_lem_288.2.1]
        simpa using coeff_ne_zero_of_val_lem
      have linear_recurrence_eq_lem_500 : (h_step_hyp_52568 (s i) (T i j w) (matrix_det_ne_zero_of_lin_indep_lem_4 (s j)))⁻¹ • h_step_hyp_52568 (s i) (T i j w) = h_step_hyp_52568 (s j) w := by
        rw [h_step_hyp_1624, Pi.smul_apply, smul_eq_mul, matrix_linear_exists_lem_288.2.1, mul_one, inv_inv, smul_inv_smul₀ coeff_ne_zero_of_val_lem]
      have linear_recurrence_eq_lem_320 : (h_step_hyp_52568 (s i) (T i j w) (matrix_det_ne_zero_of_lin_indep_lem_4 (s j)))⁻¹ • h_step_hyp_52568 (s i) (T i j w) ∈ prodDef_86 (s j) := by
        rw [linear_recurrence_eq_lem_500]
        exact matrix_linear_exists_lem_288.2.2
      refine ⟨?_, ?_, h_step_hyp_26526⟩
      · rw [hV]
        exact ⟨hTU, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320⟩
      · obtain ⟨h_subset_hyp_200, h_step_hyp_43556, -⟩ := hT j i (T i j w) hTU linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320
        exact inj j _ h_subset_hyp_200 w h_mem_hyp_2694 (by rw [h_step_hyp_43556, linear_recurrence_eq_lem_500])
    · intro k j
      exact ⟨(hχ k).1.comp ((hch (s j)).smooth.restrict_scalars ℝ)
        (fun w hw => (pt j w hw).1.1), fun w _ => ((hχ k).2.1 _).1⟩
    · intro k i j w hw
      rw [hV] at hw
      obtain ⟨h_mem_hyp_2694, coeff_ne_zero_of_val_lem, hmem⟩ := hw
      obtain ⟨-, h_step_hyp_1624, -⟩ := hT i j w h_mem_hyp_2694 coeff_ne_zero_of_val_lem hmem
      show χ k (h_step_hyp_52568 (s i) (T i j w)) = χ k (h_step_hyp_52568 (s j) w)
      rw [h_step_hyp_1624]
      exact ((hχ k).2.1 _).2 _ (inv_ne_zero coeff_ne_zero_of_val_lem)
    · intro i j w hw
      by_contra coeff_ne_zero_of_val_lem
      apply hw.2
      obtain ⟨h1, h2⟩ := h_step_hyp_27480 i _ coeff_ne_zero_of_val_lem
      rw [hV]
      exact ⟨hw.1, h1, h_log_le_hyp_870 i h2⟩
    · intro j
      refine ⟨{w ∈ MatrixLinearNs192 (s j) | h_step_hyp_52568 (s j) w ∈ C j}, Set.sep_subset _ _,
        (hch (s j)).compact _ (h_log_le_hyp_870 j) (hC j), ?_⟩
      intro w hw
      by_contra coeff_ne_zero_of_val_lem
      apply hw.2
      obtain ⟨-, h2⟩ := h_step_hyp_27480 j _ coeff_ne_zero_of_val_lem
      refine ⟨hw.1, ?_⟩
      rwa [(pt j w hw.1).2.1, inv_one, one_smul] at h2
    · intro j w hw
      exact hsum _ (pt j w hw).1
    · intro j
      exact ⟨(mvpolyPolyDef_402 K X (p + 1) _ _ _ _ _ _ (MatrixLinearNs192 (s j)) _ (h j) (hch (s j))
        (hch (s j)).isOpen.1 subset_rfl (hh j)).1, fun l => (mvpolyPolyDef_402 K X (p + 1) _ _ _ _ _ _
          (MatrixLinearNs192 (s j)) _ (matrixMatrixDef_114 j l) (hch (s j)) (hch (s j)).isOpen.1 subset_rfl (hbf j l)).1⟩
    · intro j w hw hnz
      exact val_fld_3416 K X p t _ _ _ _ _ _ c y (h j w) (matrixMatrixDef_114 j) (hch (s j)) (hbf j) w hw
        (hh j w hw) hnz
    · intro i j w hw
      exact (h_mem_hyp_1504 i j w hw).1
    · intro i j w hw hnz
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← (h_mem_hyp_1504 i j w hw).2 hnz l, sum_eq_lem_1792]

  have h0 := prop_fld_1966 (p + 1) (Fin r) _ _ _ _ _ _ hA
  by_contra hs
  have hsj : ∀ j, combinatorics_graph_lt_lem_2 (polyDef_4 (s j)) c y ≠ 0 := by
    intro j hj
    apply hs
    rw [((val_fld_3860 ℂ K p t D c y 0).2 (polyDef_4 (s j)) (submoduleDef_176 (s j)) (hch (s j)).dual).2.2, hj, mul_zero]
  obtain ⟨P0, hP0, abs_sum_le_lem_246⟩ :=
    (val_fld_3032 K X).2 (Finset.univ.image fun j => (combinatorics_graph_lt_lem_2 (polyDef_4 (s j)) c y)⁻¹)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum P0 hP0]; exact one_ne_zero)
  obtain ⟨polynomial_rings_eq_lem_496, val_fld_5594⟩ := h_step_hyp_27480 k P0 hk
  have hP1 := (scale ℂ K X P0 _ (inv_ne_zero polynomial_rings_eq_lem_496)).1 hP0
  obtain ⟨w, h_mem_hyp_2694, h_step_hyp_44190⟩ := (hch (s k)).combinatorics_graph_eq_lem_462 _ (h_log_le_hyp_870 k val_fld_5594) hP1 (by simp [polynomial_rings_eq_lem_496])
  have zmodDef_48 := hh k w h_mem_hyp_2694
  rw [h0 k w h_mem_hyp_2694, h_step_hyp_44190] at zmodDef_48
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := abs_sum_le_lem_246 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact polynomial_rings_not_lem_40 core_arithmetic_eq_lem_6184 hP1 (hsj k) zmodDef_48
    ((scale ℂ K X P0 _ (inv_ne_zero polynomial_rings_eq_lem_496)).2 _ _ core_arithmetic_eq_lem_15176)


end Arithmetic2.PolynomialRingsNs1682
