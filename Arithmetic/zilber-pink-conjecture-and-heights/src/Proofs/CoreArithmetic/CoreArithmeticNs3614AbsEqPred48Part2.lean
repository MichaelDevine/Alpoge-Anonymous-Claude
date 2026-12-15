module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614LogCardSumPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : ConvexMeasureNs2180 B}

def IsAbsEqPred48 (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → matrix_linear_mem_lem_2650 X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => propIndicator (x = h.1 v)
  | .inr q, h, x => propIndicator (q.isLeft → x.2 = h.2.2 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) * propIndicator (hz q → x.1 = h.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q))

def IsSumEqPred (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀) (hz : Q D → Prop) :
    (∀ p, matrix_linear_mem_lem_2650 X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun h => T₀ h.2.1 h.2.2 h.1) (IsAbsEqPred48 hz)

variable (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀)

theorem core_arithmetic_eq_of_sum_lem_10 (x : ∀ p, matrix_linear_mem_lem_2650 X₀ (fun _ : Q D => Z₀ × W₀) p) : IsSumEqPred T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, propIndicator (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [IsSumEqPred, mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type, Fintype.prod_sum_type, IsAbsEqPred48, polynomial_rings_dvd_of_mvpoly_poly_lem, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, core_arithmetic_eq_zero_lem_910, mul_one, prod_const_one, Prod.ext_iff, forall_and, prod_eq_lem_524]
  simp only [prod_mul_distrib, prod_eq_lem_438]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp only [eq_self_iff_true, implies_true, core_arithmetic_eq_zero_lem_910, one_mul]
    exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by ring
  · exact fun ξ hξ => by simp [core_arithmetic_eq_zero_lem_742 (mt funext hξ.symm)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem core_arithmetic_eq_of_sum_lem_84 (x : ∀ p, matrix_linear_mem_lem_2650 X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.coreArithmeticDef_24 D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, propIndicator (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => ?_
  split_ifs with h
  · rw [core_arithmetic_eq_zero_lem_194 h, one_mul]
  · rw [core_arithmetic_eq_zero_lem_742 h, zero_mul]

def MatrixLinearNs2798 {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, matrix_linear_mem_lem_2650 Y (fun _ => M) p') → matrix_linear_mem_lem_2650 Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.convexMeasureDef_372 D.convexMeasureDef_372) q))

theorem core_arithmetic_eq_lem_882 :
    TensorRestricts (push (Sum.map id Sum.inl) (T₀.coreArithmeticDef_24 D.node)) (IsSumEqPred (D := D) T₀ fun _ => True) := by
  have key (z : Z₀) : ∑ ι : Z₀, propIndicator (ι = z) = 1 := by simpa using sum_eq_lem_1458 z fun _ => (1 : ℚ)
  refine (TensorRestricts.sub' (T := IsSumEqPred T₀ fun q => q.isLeft) MatrixLinearNs2798 fun z => ?_).trans ?_
  · rw [core_arithmetic_eq_of_sum_lem_10, PlacedTensorLiouville.push, core_arithmetic_eq_of_sum_lem_84] <;> rfl
  unfold IsSumEqPred
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.core_arithmetic_eq_lem_20506 id fun _ _ _ => by simp [IsAbsEqPred48]
  all_goals
    refine Loc.core_arithmetic_prop_lem_8 (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, (y : Z₀ × W₀).2)) fun _ _ _ => ?_
  all_goals simp [IsAbsEqPred48, key]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem core_arithmetic_ne_zero_of_surj_lem (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.coreArithmeticDef_24 D.node ≠ 0 := by
  obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, T₀ z w ξ ≠ 0 := by simpa [funext_iff] using h0
  have key (z' : B → Z₀) (w' : B → W₀) : propIndicator (∀ a, (z (D.node a), w (D.node a)) =
      (z' (D.node a), w' (D.node a))) = propIndicator (w = w' ∧ z = z') :=
    core_arithmetic_eq_lem_7614 ⟨fun hh => ⟨funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).2),
      funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
  intro hc
  have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
  simp only [core_arithmetic_eq_of_sum_lem_84, key, prod_eq_lem_524, mul_assoc, sum_eq_lem_1806, Pi.zero_apply] at e
  exact h e

variable (t : CoreArithmeticNs3194 D Z W) (T : ConvexMeasureNs1988 B Z W V X)

def IsAbsEqPred26 : ∀ p, (∀ v, X v) × ComplexAnalyticNs196 t → matrix_linear_mem_lem_2650 X (fun _ : Q D => MatrixLinearNs1814 t × CoreArithmeticNs96 t) p → ℚ
  | .inl v, h, x => propIndicator (x = h.1 v)
  | .inr q, h, x => artinGaloisDef_450 t (IsCoreArithmeticExistsPred314 univ q) q (core_arithmetic_eq_lem_13762 t q h.2) x.1 x.2

def arithmeticAction : (∀ p, matrix_linear_mem_lem_2650 X (fun _ : Q D => MatrixLinearNs1814 t × CoreArithmeticNs96 t) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun h => IsCoreArithmeticEqPred178 t T h.2.1 h.1) (IsAbsEqPred26 t)

def absDef_536 : ∀ p, matrix_linear_mem_lem_2650 X t.CoreArithmeticStruct234 p → matrix_linear_mem_lem_2650 X (fun _ : Q D => MatrixLinearNs1814 t × CoreArithmeticNs96 t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (CoreArithmeticNs96 t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem core_arithmetic_eq_lem_11012 (a : D.A) (l l' : t.MatrixLinearNs380) (m : t.AbelianHeightsNs490) (o : CoreArithmeticNs96 t) :
    artinGaloisDef_450 t (IsCoreArithmeticExistsPred314 univ (.inl a)) (.inl a) (l, m) (l', m) o = propIndicator (D.val_fld_1856 a = none → l' = l) := by
  cases h : D.val_fld_1856 a <;> simp [artinGaloisDef_450, IsCoreArithmeticExistsPred314, coreArithmeticDef_1098, h, post]

theorem core_arithmetic_eq_lem_21938 (x : ∀ p, matrix_linear_mem_lem_2650 X t.CoreArithmeticStruct234 p) :
    t.coreArithmeticDef_350 T x = arithmeticAction t T fun p => absDef_536 t p (x p) := by
  unfold CoreArithmeticNs3194.coreArithmeticDef_350
  simp only [arithmeticAction, mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type, Fintype.prod_sum_type, IsAbsEqPred26, absDef_536, core_arithmetic_eq_lem_13762,
    core_arithmetic_eq_lem_11012, core_arithmetic_iff_lem_160, core_arithmetic_eq_lem_24608, mem_univ, core_arithmetic_eq_lem_14440, core_arithmetic_eq_lem_25608, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [prod_eq_lem_438]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, core_arithmetic_eq_zero_lem_910, one_mul, mul_one, IsCoreArithmeticEqPred178]
      split_ifs with hc
      · rw [core_arithmetic_eq_zero_lem_194 hc]; ring
      · rw [core_arithmetic_eq_zero_lem_742 hc]; ring
    · exact fun m hm => by simp [core_arithmetic_eq_zero_lem_742 (mt funext hm.symm)]
  · exact fun ξ hξ => by simp [core_arithmetic_eq_zero_lem_742 (mt funext hξ.symm)]

theorem core_arithmetic_eq_lem_20540 : TensorRestricts (t.coreArithmeticDef_350 T) (arithmeticAction t T) := TensorRestricts.sub' (absDef_536 t) (core_arithmetic_eq_lem_21938 t T)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
