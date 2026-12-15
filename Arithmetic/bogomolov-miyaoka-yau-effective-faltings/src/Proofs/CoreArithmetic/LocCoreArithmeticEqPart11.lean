import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_1428 : IsMatrixLinearEqPred772 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM hS μ core_arithmetic_ne_zero_lem_264 μ1 hμ
  have sk := T.loc.skel L S
  have en : ∀ {β}, β ∈ S.coreArithmeticDef_324 ↔ β ∈ S.convexMeasureDef_14 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.coreArithmeticDef_324, S.val (S.matrix_linear_eq_lem_3368 β).1 = 2 ∧ S.log_eventually_lem_8 β ∈ S.coreArithmeticDef_324 := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have d0 : ∀ β ∈ S.coreArithmeticDef_324, S.d (S.matrix_linear_eq_lem_3368 β).1 = 0 := fun β h =>
    (hS.2 _ (S.artin_galois_ne_zero_lem_92.mpr (en.1 h).1)).mpr (by rw [S.prop_fld_1118]; exact (en.1 h).2)
  have ne : ∀ β ∈ S.coreArithmeticDef_324, S.matrix_linear_eq_lem_3368 β ∉ S.coreArithmeticDef_324 := fun β h h' => by
    have := (en.1 h').2
    rw [d0 β h] at this
    exact lt_irrefl _ this
  obtain ⟨E, CoreArithmeticNs3744, E2, -, -⟩ := coreArithmeticDef_2784 S.log_eventually_lem_8 S.coreArithmeticDef_324 (fun β h => (fa β h).2) (fun β h => (fb β h).2.2.1)
    (fun β h => (fb β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.IsAbsMemPred20 E := fun β h => ⟨(en.1 (CoreArithmeticNs3744 h)).1, fun h' => ne β (CoreArithmeticNs3744 h) (CoreArithmeticNs3744 h')⟩
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr core_arithmetic_ne_zero_lem_264
  have mid : ∀ β ∈ E, M.CoreArithmeticNs2922 b.1 β μ := fun β h => ⟨μ1, fun hn => by
    have x1 := (T.loc.coord L Ω F t hB X b S M hM β).2.2.1
    have x0 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
    exact not_le.mp fun h' => (hμ β hn).not_ge ((log_iff_lem_6 x0 μb).mpr h')⟩
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := T.matrix_linear_eq_lem_7804.insert L Ω F t hB X b S M hM E (fun _ => μ) hE mid
  obtain ⟨r1, -, r2⟩ := T.matrix_linear_eq_lem_7804.refined L Ω F S S₁ M M₁ e E new hE R
  have s1 := T.loc.skel L S₁
  let U : Set S₁.ι := e.ι '' {i | S.d i = 0}
  have PolynomialRingsNs994 : ∀ β : S.CoreArithmeticNs3758, (e.up β).1 ∈ U ↔ S.d β.1 = 0 := fun β => by
    rw [e.fst]
    exact e.ι.injective.mem_set_image
  have PolynomialRingsNs2000 : ∀ β ∈ E, new β ∉ U := fun β h ⟨i, _, hi⟩ => (R.core_arithmetic_eq_lem_5888 β h).1 i hi
  have mvpoly_poly_det_exists_lem_2 : ∀ β : S.CoreArithmeticNs3758, S₁.d (e.up β).1 = S.d β.1 := fun β => by rw [e.fst, r1]
  have PolynomialRingsNs1746 : ∀ β ∈ S.coreArithmeticDef_324, (e.up β).1 ∉ U := fun β h h' => (en.1 h).2.ne' ((PolynomialRingsNs994 β).1 h')
  have linear_recurrence_eq_lem_486 : ∀ β ∈ S.coreArithmeticDef_324, β ∉ E → S₁.matrix_linear_eq_lem_3368 (e.up β) = e.up (S.matrix_linear_eq_lem_3368 β) := fun β h h' =>
    R.keep β h' fun h'' => ne β h (CoreArithmeticNs3744 h'')
  have linear_recurrence_eq_lem_320 : ∀ β ∈ S.coreArithmeticDef_324, β ∉ E → S₁.log_eventually_lem_8 (e.up β) = S₁.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β))) ∧
      S₁.log_eventually_lem_8 (S₁.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)))) = e.up β := fun β h h' => by
    obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := fb β h
    have tt := (linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
    have complexAnalyticDef_38 : S₁.val (S₁.matrix_linear_eq_lem_3368 (e.up β)).1 = 2 := by rw [linear_recurrence_eq_lem_486 β h h', e.fst, R.val, (fa β h).1]
    obtain ⟨-, -, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := s1.2.2.2.1 _ ((R.nodes β).mpr (en.1 h).1) complexAnalyticDef_38
    have : S₁.log_eventually_lem_8 (e.up β) = S₁.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β))) := by
      rcases (artin_galois_eq_lem_10278 _ ((R.nodes _).mpr (S.artin_galois_ne_zero_lem_92.mpr f1))).mp (by rw [linear_recurrence_eq_lem_486 β h h', e.fst, e.fst, tt]) with h2 | h2
      · exact (f2 (S.inj_bij_eq_lem_2 (e.up.injective (h2.trans (linear_recurrence_eq_lem_486 β h h'))))).elim
      · rw [h2, S₁.prop_fld_1118]
    exact ⟨this, this ▸ coreArithmeticDef_2204⟩
  have artinGaloisDef_1418 : ∀ β ∈ S.coreArithmeticDef_324, β ∉ E → S.log_eventually_lem_8 β ∈ E := fun β h h' => by
    by_contra h2
    exact h' ((E2 β h).mpr h2)
  have cs : ∀ γ ∈ S₁.convexMeasureDef_14, γ.1 ∉ U → (∃ β ∈ S.coreArithmeticDef_324, γ = e.up β) ∨
      ∃ β ∈ E, γ.1 = new β ∧ (γ = S₁.matrix_linear_eq_lem_3368 (e.up β) ∨ γ = S₁.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 β))) := fun γ hγ h => by
    rcases R.all γ.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.combinatorics_graph_eq_lem_462 γ i hi.symm
      exact .inl ⟨β, en.2 ⟨(R.nodes β).mp hγ, (hS.1 _).1.lt_of_ne' fun h' => h ((PolynomialRingsNs994 β).2 h')⟩, rfl⟩
    · exact .inr ⟨β, hβ, hi.symm, ((r2 β hβ).2 γ hγ).mp hi.symm⟩
  have two : ∀ i ∈ U, genus L (S₁.K i) = 0 ∧ S₁.val i = 2 := by
    rintro _ ⟨i, hi, rfl⟩
    have matrixLinearDef_936 := (hS.1 i).2 hi
    have := sk.1 i
    rw [hi, matrixLinearDef_936] at this
    rw [e.genus, R.val]
    exact ⟨matrixLinearDef_936, by omega⟩
  have alt : ∀ γ ∈ S₁.convexMeasureDef_14, γ.1 ∉ U → (S₁.d γ.1 = 0 ↔ 0 < S₁.d (S₁.next U γ).1) := fun γ hγ h => by
    rcases cs γ hγ h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, rfl | rfl⟩
    · refine iff_of_false (by rw [mvpoly_poly_det_exists_lem_2]; exact (en.1 hβ).2.ne') (not_lt.mpr (le_of_eq ?_))
      by_cases h' : β ∈ E
      · rw [MatrixLinearNs2202.next, if_neg (by rw [(R.cut β h').1]; exact PolynomialRingsNs2000 β h'), (R.cut β h').1, (r2 β h').1]
      · rw [MatrixLinearNs2202.next, if_pos (by rw [linear_recurrence_eq_lem_486 β hβ h']; exact (PolynomialRingsNs994 _).2 (d0 β hβ)), (linear_recurrence_eq_lem_320 β hβ h').1,
          (R.cut _ (artinGaloisDef_1418 β hβ h')).2, (r2 _ (artinGaloisDef_1418 β hβ h')).1]
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      rw [MatrixLinearNs2202.next, S₁.prop_fld_1118, if_neg (PolynomialRingsNs1746 β (CoreArithmeticNs3744 hβ)), mvpoly_poly_det_exists_lem_2]
      exact (en.1 (CoreArithmeticNs3744 hβ)).2
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      have := (linear_recurrence_eq_lem_320 _ (fa β (CoreArithmeticNs3744 hβ)).2 ((E2 β (CoreArithmeticNs3744 hβ)).mp hβ)).2
      rw [(fb β (CoreArithmeticNs3744 hβ)).2.2.1] at this
      rw [MatrixLinearNs2202.next, S₁.prop_fld_1118, if_pos ((PolynomialRingsNs994 _).2 (d0 β (CoreArithmeticNs3744 hβ))), this, mvpoly_poly_det_exists_lem_2]
      exact (en.1 (fa β (CoreArithmeticNs3744 hβ)).2).2
  have mvpoly_poly_eq_lem_416 : S₁.IsCoreArithmeticEqZeroPred4 := fun i => by
    rcases R.all i with ⟨j, rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [r1, e.genus]
      exact hS.1 j
    · exact ⟨(r2 β hβ).1.ge, fun _ => (R.core_arithmetic_eq_lem_5888 β hβ).2.1⟩
  have ap : S₁.CoreArithmeticNs1634 U := by
    rintro γ hγ ⟨i, hi, hi'⟩
    obtain ⟨β, rfl⟩ := e.combinatorics_graph_eq_lem_462 γ i hi'.symm
    have n1 := (R.nodes β).mp hγ
    have matrix_linear_le_lem_2040 : S.matrix_linear_eq_lem_3368 β ∈ S.coreArithmeticDef_324 := en.2 ⟨S.artin_galois_ne_zero_lem_92.mpr n1, (hS.2 β n1).mp ((PolynomialRingsNs994 β).1 ⟨i, hi, hi'⟩)⟩
    by_cases h' : S.matrix_linear_eq_lem_3368 β ∈ E
    · have := (R.cut _ h').2
      rw [S.prop_fld_1118] at this
      rw [this]
      exact PolynomialRingsNs2000 _ h'
    · have := linear_recurrence_eq_lem_486 _ matrix_linear_le_lem_2040 h'
      rw [S.prop_fld_1118] at this
      rw [← this, S₁.prop_fld_1118]
      exact PolynomialRingsNs1746 _ matrix_linear_le_lem_2040
  refine ⟨S₁, M₁, U, h₁, ⟨fun i h => ⟨(two i h).1, .inr (two i h).2⟩, ap, fun γ hγ h _ h' => ?_⟩,
    fun i h => (two i h).2, mvpoly_poly_eq_lem_416, alt, fun γ hγ γ' hγ' coeff_ne_zero_of_val_lem h1 h2 h3 => ?_, fun γ hγ => ?_⟩
  · have := alt γ hγ fun h2 => ap γ hγ h2 h
    rw [MatrixLinearNs2202.next, if_pos h, h'] at this
    rcases (mvpoly_poly_eq_lem_416 γ.1).1.lt_or_eq with h3 | h3
    · exact h3.ne' (this.mpr h3)
    · exact (this.mp h3.symm).ne h3
  · rcases cs γ hγ h2 with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, h4⟩
    · exact ((en.1 hβ).2.ne' (mvpoly_poly_det_exists_lem_2 β ▸ h3)).elim
    · have a1 := PolynomialRingsNs1746 β (CoreArithmeticNs3744 hβ)
      have a2 := (PolynomialRingsNs994 _).2 (d0 β (CoreArithmeticNs3744 hβ))
      rcases ((r2 β hβ).2 γ' hγ').mp (h1 ▸ hi) with h5 | h5 <;> rcases h4 with h4 | h4
      · exact (coeff_ne_zero_of_val_lem (h4.trans h5.symm)).elim
      · rw [h4, h5, S₁.prop_fld_1118, S₁.prop_fld_1118]
        exact iff_of_true a2 a1
      · rw [h4, h5, S₁.prop_fld_1118, S₁.prop_fld_1118]
        exact iff_of_false a1 (not_not.mpr a2)
      · exact (coeff_ne_zero_of_val_lem (h4.trans h5.symm)).elim
  · obtain ⟨n1, polynomial_rings_not_lem_24⟩ := Finset.mem_filter.mp hγ
    have hU : γ.1 ∉ U := by
      rintro ⟨i, hi, hi'⟩
      rw [← hi', r1, hi] at polynomial_rings_not_lem_24
      exact lt_irrefl _ polynomial_rings_not_lem_24
    rcases cs γ n1 hU with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, -⟩
    · by_cases h' : β ∈ E
      · rw [if_neg (by rw [(R.cut β h').1]; exact PolynomialRingsNs2000 β h'), ComplexAnalyticNs64.mvpolyPolySuppDef, (R.cut β h').1, R.par]
        have := (hm β h').1.combinatorics_graph_eq_lem_3662 core_arithmetic_ne_zero_lem_264 0
        rw [map_zero, sub_zero, map_zero] at this
        rw [this, max_eq_left zero_le]
      · rw [if_pos (by rw [linear_recurrence_eq_lem_486 β hβ h']; exact (PolynomialRingsNs994 _).2 (d0 β hβ)), ComplexAnalyticNs64.mvpolyPolySuppDef, linear_recurrence_eq_lem_486 β hβ h', e.fst, e.v, R.par]
        exact hμ β (en.1 hβ).1
    · rw [hi, (r2 β hβ).1] at polynomial_rings_not_lem_24
      exact (lt_irrefl _ polynomial_rings_not_lem_24).elim

end Arithmetic2.Parshin.Loc
