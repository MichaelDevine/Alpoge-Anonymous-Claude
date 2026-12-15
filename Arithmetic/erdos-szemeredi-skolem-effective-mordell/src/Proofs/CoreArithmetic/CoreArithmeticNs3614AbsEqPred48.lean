module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614LogCardSum

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : ConvexMeasureNs2180 B}

def IsAbsEqPred48 (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → matrix_linear_mem_lem_2650 X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => propIndicator (x = h.1 v)
  | .inr q, h, x => propIndicator (q.isLeft → x.2 = h.2.2 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) * propIndicator (hz q → x.1 = h.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q))

def IsSumEqPred (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, matrix_linear_mem_lem_2650 X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun h => T₀ h.2.1 h.2.2 h.1) (IsAbsEqPred48 hz)

variable (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀)

theorem core_arithmetic_eq_of_sum_lem_10 (x : ∀ p, matrix_linear_mem_lem_2650 X₀ (fun _ : Q D => Z₀ × W₀) p) : IsSumEqPred T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, propIndicator (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [IsSumEqPred, mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), IsAbsEqPred48, ← prod_eq_lem_524, prod_eq_lem_438, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact core_arithmetic_eq_lem_7614 ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (core_arithmetic_eq_zero_lem_742 core_arithmetic_eq_lem_15176.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem core_arithmetic_eq_of_sum_lem_84 (x : ∀ p, matrix_linear_mem_lem_2650 X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.coreArithmeticDef_24 D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, propIndicator (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [ConvexMeasureNs1988.coreArithmeticDef_24, propIndicator, ite_mul, one_mul, zero_mul]

def MatrixLinearNs2798 {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, matrix_linear_mem_lem_2650 Y (fun _ => M) p') → matrix_linear_mem_lem_2650 Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.convexMeasureDef_372 D.convexMeasureDef_372) q))

theorem core_arithmetic_eq_lem_882 : TensorRestricts (push (Sum.map id Sum.inl) (T₀.coreArithmeticDef_24 D.node)) (IsSumEqPred (D := D) T₀ fun _ => True) := by
  refine TensorRestricts.trans (T := IsSumEqPred T₀ fun q => q.isLeft)
    (TensorRestricts.sub' MatrixLinearNs2798 fun z => by rw [core_arithmetic_eq_of_sum_lem_10, push, core_arithmetic_eq_of_sum_lem_84]; rfl) ?_
  refine core_arithmetic_prop_lem_2024 (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.core_arithmetic_eq_lem_20506 id fun _ _ _ => rfl
  · exact Loc.core_arithmetic_eq_lem_20506 id fun _ _ _ => by simp [IsAbsEqPred48]
  · exact Loc.core_arithmetic_prop_lem_8 (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [IsAbsEqPred48] using (sum_eq_lem_1458 (h.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem core_arithmetic_ne_zero_of_surj_lem (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.coreArithmeticDef_24 D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [core_arithmetic_eq_of_sum_lem_84, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (core_arithmetic_eq_zero_lem_742 fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (core_arithmetic_eq_zero_lem_742 fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : CoreArithmeticNs3194 D Z W) (T : ConvexMeasureNs1988 B Z W V X)

def IsAbsEqPred26 : ∀ p, (∀ v, X v) × ComplexAnalyticNs196 t → matrix_linear_mem_lem_2650 X (fun _ : Q D => MatrixLinearNs1814 t × CoreArithmeticNs96 t) p → ℚ
  | .inl v, h, x => propIndicator (x = h.1 v)
  | .inr q, h, x => artinGaloisDef_450 t (IsCoreArithmeticExistsPred314 univ q) q (core_arithmetic_eq_lem_13762 t q h.2) x.1 x.2

def arithmeticAction : (∀ p, matrix_linear_mem_lem_2650 X (fun _ : Q D => MatrixLinearNs1814 t × CoreArithmeticNs96 t) p) → ℚ := mvpoly_poly_lin_indep_le_lem (fun h => IsCoreArithmeticEqPred178 t T h.2.1 h.1) (IsAbsEqPred26 t)

def absDef_536 : ∀ p, matrix_linear_mem_lem_2650 X t.CoreArithmeticStruct234 p → matrix_linear_mem_lem_2650 X (fun _ : Q D => MatrixLinearNs1814 t × CoreArithmeticNs96 t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (CoreArithmeticNs96 t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem core_arithmetic_eq_lem_11012 (a : D.A) (l l' : t.MatrixLinearNs380) (m : t.AbelianHeightsNs490) (o : CoreArithmeticNs96 t) :
    artinGaloisDef_450 t (IsCoreArithmeticExistsPred314 univ (.inl a)) (.inl a) (l, m) (l', m) o = propIndicator (D.val_fld_1856 a = none → l' = l) := by
  cases h : D.val_fld_1856 a with
  | none => rw [core_arithmetic_eq_lem_25608 t (by simp [IsCoreArithmeticExistsPred314, coreArithmeticDef_1098, h])]; simp
  | some i => rw [core_arithmetic_eq_lem_14440 t ⟨i, mem_univ i, h⟩]; simp [post]

theorem core_arithmetic_eq_lem_21938 (x : ∀ p, matrix_linear_mem_lem_2650 X t.CoreArithmeticStruct234 p) : t.coreArithmeticDef_350 T x = arithmeticAction t T fun p => absDef_536 t p (x p) := by
  rw [arithmeticAction, mvpoly_poly_lin_indep_le_lem, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, CoreArithmeticNs3194.coreArithmeticDef_350]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, IsAbsEqPred26, absDef_536, core_arithmetic_eq_lem_11012, core_arithmetic_eq_lem_14440 t (core_arithmetic_iff_lem_160.2 (mem_univ _)),
        core_arithmetic_eq_lem_25608 t core_arithmetic_eq_lem_24608, prod_eq_lem_438, post, core_arithmetic_eq_lem_13762, Function.update_self, prod_const_one, core_arithmetic_eq_zero_lem_910, IsCoreArithmeticEqPred178]
      split_ifs with hx
      · rw [core_arithmetic_eq_zero_lem_194 hx]
        ring
      · rw [core_arithmetic_eq_zero_lem_742 hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (core_arithmetic_eq_lem_25608 t core_arithmetic_eq_lem_24608 ..).trans (core_arithmetic_eq_zero_lem_742 fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (core_arithmetic_eq_zero_lem_742 core_arithmetic_eq_lem_15176.symm))

theorem core_arithmetic_eq_lem_20540 : TensorRestricts (t.coreArithmeticDef_350 T) (arithmeticAction t T) := TensorRestricts.sub' (absDef_536 t) (core_arithmetic_eq_lem_21938 t T)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
