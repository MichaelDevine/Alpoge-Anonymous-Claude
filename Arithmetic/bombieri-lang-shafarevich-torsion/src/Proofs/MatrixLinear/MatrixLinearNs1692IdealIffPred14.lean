import Proofs.PolynomialRings.PolynomialRingsNs1080HomArtinGaloisNs1088
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.MatrixLinearNs1692
open MvPolynomial Filter DynamicalSetting PolynomialRingsNs2250.A
variable {ι : Type} [Fintype ι] {U Z : Set (ι → ℂ)}

def IsIdealIffPred14 (Z : Set (ι → ℂ)) : Ideal (CoreArithmeticNs226 ι) := ⨅ x ∈ Z, RingHom.ker (eval x)
omit [Fintype ι] in
theorem ideal_iff_lem_86 {A : CoreArithmeticNs226 ι} : A ∈ IsIdealIffPred14 Z ↔ ∀ x ∈ Z, eval x A = 0 := by simp only [IsIdealIffPred14, Ideal.mem_iInf, RingHom.mem_ker]

omit [Fintype ι] in
theorem matrix_linear_eq_lem_4840 {b : ℕ} (h : LinearRecurrenceNs138 b U Z) : Closed2 U Z := by
  obtain ⟨A, -, e⟩ := h
  exact ⟨Set.range A, e.trans (Set.ext fun x => and_congr_right fun _ => (Set.forall_mem_range (p := fun B => eval x B = 0)).symm)⟩

theorem matrix_linear_eventually_lem_50 (h : Closed2 U Z) : ∀ᶠ b in atTop, LinearRecurrenceNs138 b U Z := by
  obtain ⟨T, e⟩ := h
  obtain ⟨S, hS⟩ : (Ideal.span T).FG := IsNoetherian.noetherian _
  filter_upwards [eventually_ge_atTop S.card, eventually_ge_atTop (S.sup totalDegree)] with b h1 h2
  refine ⟨fun i => if h : (i : ℕ) < S.card then (S.equivFin.symm ⟨i, h⟩).1 else 0, fun i => ?_, e.trans (Set.ext fun x => and_congr_right fun _ =>
    ⟨fun h i => ?_, fun h A hA => ?_⟩)⟩
  · dsimp only
    split_ifs with h
    · exact (Finset.le_sup (f := totalDegree) (S.equivFin.symm ⟨i, h⟩).2).trans h2
    · simp
  · dsimp only
    split_ifs with h'
    · exact (Ideal.span_le (I := RingHom.ker (eval x))).2 h (hS.le (Ideal.subset_span (S.equivFin.symm ⟨i, h'⟩).2))
    · exact map_zero _
  · refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun B hB => ?_) (hS.ge (Ideal.subset_span hA))
    have := h ⟨S.equivFin ⟨B, hB⟩, (S.equivFin ⟨B, hB⟩).2.trans_le h1⟩
    simpa using this

theorem matrix_linear_eventually_lem_154 (polynomial_rings_eq_lem_818 : IdealPrimeStruct74) (op : ∀ x ∈ U, ∃ g : CoreArithmeticNs226 ι, eval x g ≠ 0 ∧ ∀ y, eval y g ≠ 0 → y ∈ U) (h : Irred U Z) : ∀ᶠ b in atTop, LinearRecurrenceNs138 b U Z ∧ IsMvpolyPolyEqZeroPred22 b Z := by
  refine (matrix_linear_eventually_lem_50 h.1).and ?_
  obtain ⟨⟨T, e⟩, ⟨x, hx⟩, pr⟩ := h
  obtain ⟨g, matrixLinearDef_936, hg⟩ := op x (e.le hx).1
  refine polynomial_rings_eq_lem_818 ι (IsIdealIffPred14 Z) Z ⟨fun t => ?_, fun {A B} m => (pr A B (ideal_iff_lem_86.1 m)).imp ideal_iff_lem_86.2 ideal_iff_lem_86.2⟩ (fun y hy A m => ideal_iff_lem_86.1 m y hy)
    (mem_iInf_of_mem g (mem_iInf_of_mem (fun m => matrixLinearDef_936 (ideal_iff_lem_86.1 m x hx)) fun y hy =>
      e.ge ⟨hg y hy.2, fun A hA => hy.1 (ideal_iff_lem_86.2 fun z hz => (e.le hz).2 A hA)⟩))
  exact matrixLinearDef_936 (ideal_iff_lem_86.1 (t.ge (Submodule.mem_top (x := g))) x hx)

theorem polynomialRingsDef_42 (ideal_eq_lem_406 : PolynomialRingsStruct272) (polynomial_rings_eq_lem_818 : IdealPrimeStruct74) : IsSchemesCurvesExistsPred78 := by
  refine fun N M => ⟨fun Y => ⟨fun b h => ⟨⟨matrix_linear_eq_lem_4840 h.1, ideal_eq_lem_406 _ b Y h.2.1⟩, h.2.2⟩, fun h => (matrix_linear_eventually_lem_154 polynomial_rings_eq_lem_818 (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun Γ => ⟨fun b h => ⟨⟨matrix_linear_eq_lem_4840 h.1, ideal_eq_lem_406 _ b Γ h.2.1⟩, h.2.2⟩, fun h => (matrix_linear_eventually_lem_154 polynomial_rings_eq_lem_818 (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun R h => matrix_linear_eventually_lem_50 h⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨X i, (eval_X i).trans_ne hi, fun y hy => Function.ne_iff.2 ⟨i, (eval_X i).symm.trans_ne hy⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2
    refine ⟨X (.inl i) * X (.inr j), ?_, fun y hy => ?_⟩
    · rw [map_mul, eval_X, eval_X]
      exact mul_ne_zero hi hj
    · rw [map_mul, eval_X, eval_X] at hy
      exact ⟨Function.ne_iff.2 ⟨i, left_ne_zero_of_mul hy⟩, Function.ne_iff.2 ⟨j, right_ne_zero_of_mul hy⟩⟩
end PolynomialRingsNs1080.MatrixLinearNs1692
