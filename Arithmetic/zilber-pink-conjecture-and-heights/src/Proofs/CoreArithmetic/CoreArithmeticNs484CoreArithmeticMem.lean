import Proofs.PolynomialRings.CoreArithmeticNs1418PolynomialRings1176
import Proofs.MatrixLinear.CoreArithmeticNs484SumExists6

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.CoreArithmeticNs484
open Finset Matrix MatrixLinearNs2726 MatrixLinearNs2726.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (CoreArithmeticNs2252 ι)} {D D' : ℕ} {f f' : polynomialRingsDef_1176 ι}

theorem core_arithmetic_mem_lem_984 (D : ℕ) (z : ℂ) : CoreArithmeticNs2090 L D fun _ => z := ⟨matrix_linear_mem_lem_932 _, matrix_linear_mem_lem_932 _⟩
theorem core_arithmetic_le_lem_1896 {u : CoreArithmeticNs2252 ι} (h : u ∈ W L ^ D) : CoreArithmeticNs2090 L D fun x => (u x : ℂ) := ⟨h, matrix_linear_mem_lem_932 0⟩
theorem core_arithmetic_mem_lem_1240 (h : CoreArithmeticNs2090 L D f) (hD : D ≤ D') : CoreArithmeticNs2090 L D' f := ⟨up hD h.1, up hD h.2⟩
theorem core_arithmetic_eq_lem_20576 (hL : ∀ u ∈ L, u ∈ L') (h : CoreArithmeticNs2090 L D f) : CoreArithmeticNs2090 L' D f := ⟨core_arithmetic_prop_lem_12 hL h.1, core_arithmetic_prop_lem_12 hL h.2⟩
theorem core_arithmetic_eq_lem_6902 (h : CoreArithmeticNs2090 L D f) (h' : CoreArithmeticNs2090 L D f') : CoreArithmeticNs2090 L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem core_arithmetic_eq_lem_12706 (h : CoreArithmeticNs2090 L D f) : CoreArithmeticNs2090 L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem core_arithmetic_eq_lem_24750 (h : CoreArithmeticNs2090 L D f) (h' : CoreArithmeticNs2090 L D' f') : CoreArithmeticNs2090 L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.matrix_linear_mem_lem_20 h.1 h'.1) (A.matrix_linear_mem_lem_20 h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.matrix_linear_mem_lem_20 h.1 h'.2) (A.matrix_linear_mem_lem_20 h.2 h'.1))⟩
theorem sum_mem_lem_2050 (z : ℂ) (h : CoreArithmeticNs2090 L D f) : CoreArithmeticNs2090 L D fun x => z * f x := core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 (core_arithmetic_mem_lem_984 0 z) h) (zero_add D).le

theorem card_abs_sum_mem_lem_2 {κ : Type} (s : Finset κ) {F : κ → polynomialRingsDef_1176 ι} (h : ∀ i, CoreArithmeticNs2090 L D (F i)) : CoreArithmeticNs2090 L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact core_arithmetic_mem_lem_984 D 0
  | cons a s _ ih => simp only [sum_cons]; exact core_arithmetic_eq_lem_6902 (h a) ih

theorem card_prod_mem_lem_64 {κ : Type} (s : Finset κ) {F : κ → polynomialRingsDef_1176 ι} (h : ∀ i, CoreArithmeticNs2090 L D (F i)) :
    CoreArithmeticNs2090 L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact core_arithmetic_mem_lem_984 _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 (h a) ih) (by rw [add_one_mul, add_comm])

theorem core_arithmetic_eq_of_matrix_lem_288 {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, CoreArithmeticNs2090 L D fun x => P x i j) (h' : ∀ i j, CoreArithmeticNs2090 L D' fun x => Q x i j) (i : l) (j : n) :
    CoreArithmeticNs2090 L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact card_abs_sum_mem_lem_2 _ fun k => core_arithmetic_eq_lem_24750 (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem det_card_eq_lem (h : ∀ i j, CoreArithmeticNs2090 L D fun x => P x i j) : CoreArithmeticNs2090 L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact card_abs_sum_mem_lem_2 _ fun σ => sum_mem_lem_2050 _ (card_prod_mem_lem_64 _ fun i => h _ i)

theorem card_abs_eq_lem_22 (h : ∀ i j, CoreArithmeticNs2090 L D fun x => P x i j) (i j : n) : CoreArithmeticNs2090 L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine det_card_eq_lem fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact core_arithmetic_mem_lem_984 _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem core_arithmetic_eq_lem_20082 {g : ℕ} (p : CoreArithmeticNs1322 g) : CoreArithmeticNs2090 (ConvexMeasureNs386 g) 3 fun t => sumDef_8 t p :=
  core_arithmetic_eq_lem_6902 (core_arithmetic_le_lem_1896 (up (by norm_num) (matrix_linear_le_lem_2234 (submodule_mem_lem_370 (.inl p)))))
    (core_arithmetic_eq_lem_24750 (core_arithmetic_le_lem_1896 (core_arithmetic_prop_lem_12 (List.subset_append_right _ (ArtinGaloisNs1838 g)) (matrix_linear_mem_lem_1608 p.1.1 p.1.2))) (core_arithmetic_mem_lem_984 0 _))

theorem core_arithmetic_eq_lem_7582 {g : ℕ} (p : CoreArithmeticNs1322 g) : CoreArithmeticNs2090 (ConvexMeasureNs386 g) 7 fun t => Complex.exp (2 * π * Complex.I * sumDef_8 t p) := by
  simp only [sumDef_8, matrixDef_400, exp_eq_lem_20]
  have a : CoreArithmeticNs2090 (ConvexMeasureNs386 g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    core_arithmetic_eq_lem_6902 (core_arithmetic_mem_lem_984 1 1) (sum_mem_lem_2050 _ (core_arithmetic_le_lem_1896 ((pow_one (W _)).ge (matrix_linear_mem_of_submodule_matrix_lem_6 _))))
  have w : CoreArithmeticNs2090 (ConvexMeasureNs386 g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    core_arithmetic_le_lem_1896 (matrix_linear_le_lem_2234 (abelianHeightsDef_260 (List.mem_append_right _ (matrix_linear_mem_lem_2074 (fun l (t : CoreArithmeticNs2664 g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : CoreArithmeticNs2090 (ConvexMeasureNs386 g) 1 fun t => ((Real.exp (-(2 * π) * absDef_186 p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    core_arithmetic_le_lem_1896 (abelianHeightsDef_260 (matrix_linear_mem_lem_2074 (fun (p : CoreArithmeticNs1322 g) t => Real.exp (-(2 * π) * absDef_186 p.1.1 p.1.2 t)) p))
  have q := core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_24750 a a) w
  exact core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_24750 q q) e

variable [Fintype ι]

theorem core_arithmetic_le_lem_1208 (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : CoreArithmeticNs2090 L D f) : ContDiff ℝ ω f := diff_eq_lem_128 (submodule_abs_eq_lem_22 hL h.1) (submodule_abs_eq_lem_22 hL h.2)

variable [DecidableEq ι]

theorem core_arithmetic_eq_lem_2402 (h : IsMatrixLinearMemPred44 D L) (hD : D ≤ D') : IsMatrixLinearMemPred44 D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem core_arithmetic_exists_lem_510 (h_step_hyp_3546 : NormStruct40) (h : CoreArithmeticNs2090 L D f) (hL : IsMatrixLinearMemPred44 D' L) : IsPolynomialRingsEqPred1404 f ∧ ∀ j, CoreArithmeticNs2090 L (D + D') (derivDef_70 j f) :=
  ((h_step_hyp_3546 ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem core_arithmetic_exists_lem_1192 (adj : IsMatrixLinearEqZeroPred12) (h_step_hyp_3546 : NormStruct40) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : CoreArithmeticNs2090 L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : IsMatrixLinearMemPred44 D L) (hK : CardStruct90 L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (CoreArithmeticNs2090 L' 1 fun x => (f x)⁻¹) ∧ IsMatrixLinearMemPred44 (2 + (D + D)) L' ∧ CardStruct90 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (h_step_hyp_3546 ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := core_arithmetic_exists_lem_510 h_step_hyp_3546 h hL
  have matrix_linear_le_lem_2338 : IsPolynomialRingsEqPred1404 fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), polynomial_rings_le_lem_1128 (core_arithmetic_eq_lem_2402 hL (by omega)) fun _ => ⟨matrix_linear_le_lem_2338, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => matrix_linear_le_lem_2338) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show derivDef_70 j (fun x => (f x)⁻¹) = _ from funext fun x => deriv_eq_of_diff_lem_16 ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact sum_mem_lem_2050 _ (core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_24750 (a3 ()) (a3 ())) (core_arithmetic_eq_lem_20576 a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [core_arithmetic_mem_lem_984 _ _, core_arithmetic_mem_lem_1240 h hD, core_arithmetic_mem_lem_984 _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end CoreArithmeticNs1418.CoreArithmeticNs484
