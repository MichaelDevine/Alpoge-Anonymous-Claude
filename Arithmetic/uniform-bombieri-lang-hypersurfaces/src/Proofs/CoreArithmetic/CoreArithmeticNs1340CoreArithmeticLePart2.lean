module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem core_arithmetic_le_lem_4700 (ψ : TensorLiouvilleExtNs P B G) {S : ConvexMeasureNs1988 B Z' W' V X'} {T : ConvexMeasureNs1988 B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : ConvexMeasureNs1988 B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.TensorRestricts U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [prod_eq_lem_392 (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have core_arithmetic_exists_lem_630 : U.CoreArithmeticNs24 T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun core_arithmetic_eq_lem_7230 => hz (funext fun b => ?_)
      rw [← core_arithmetic_eq_lem_7230 b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y core_arithmetic_exists_lem_630 hU)

variable (D : ConvexMeasureNs2180 B)

abbrev CoreArithmeticStruct218 : Type := {a : D.A // D.val_fld_1856 a = none} ⊕ D.J

def coreArithmeticDef_2740 : CoreArithmeticStruct218 D → B := Sum.elim (fun a => D.node a) D.convexMeasureDef_774

abbrev ConvexMeasureNs1122 (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def coreArithmeticDef_1500 : CoreArithmeticStruct218 D → ConvexMeasureNs1122 D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (MatrixLinearNs380 AbelianHeightsNs490 : Type) (Dc : D.J → Type)

@[reducible] def CoreArithmeticStruct368 (X : V → Type) : ConvexMeasureNs1122 D V → Type :=
  matrix_linear_mem_lem_2650 (matrix_linear_mem_lem_2650 X (matrix_linear_mem_lem_2650 (fun _ => MatrixLinearNs380) (matrix_linear_mem_lem_2650 Dc fun _ => AbelianHeightsNs490))) fun j => MatrixLinearNs380 × Dc j × AbelianHeightsNs490

def IsAbsEqPred4 (T : ConvexMeasureNs1988 B Z W V X) : ConvexMeasureNs1988 B (Z × MatrixLinearNs380) W (ConvexMeasureNs1122 D V) (CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.val_fld_1856 a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.convexMeasureDef_774 j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def coreArithmeticDef_324 : D.J ⊕ D.J → Bool → ConvexMeasureNs1122 D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def IsCoreArithmeticEqPred2846 : V ⊕ CoreArithmeticStruct218 D → ConvexMeasureNs1122 D V := Sum.elim (fun v => .inl (.inl v)) (coreArithmeticDef_1500 D)

variable [Fintype MatrixLinearNs380] [Nonempty MatrixLinearNs380] [Fintype AbelianHeightsNs490] [Nonempty AbelianHeightsNs490] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance h_step_hyp_3810 (p : ConvexMeasureNs1122 D V) : Fintype (CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) :=
  inferInstanceAs (Fintype (matrix_linear_mem_lem_2650 (matrix_linear_mem_lem_2650 X (matrix_linear_mem_lem_2650 (fun _ => MatrixLinearNs380) (matrix_linear_mem_lem_2650 Dc fun _ => AbelianHeightsNs490))) (fun j => MatrixLinearNs380 × Dc j × AbelianHeightsNs490) p))

open Classical in
def IsCoreArithmeticEqPred164 (T : ConvexMeasureNs1988 B Z W V X) : ConvexMeasureNs1988 B ((Z × MatrixLinearNs380) × Unit) (W × Unit) (ConvexMeasureNs1122 D V) fun _ =>
    (∀ p, matrix_linear_mem_lem_2650 X (fun _ : CoreArithmeticStruct218 D => MatrixLinearNs380) p) × ∀ e, matrix_linear_mem_lem_2650 Dc (fun _ : D.J => AbelianHeightsNs490) e :=
  ((T.coreArithmeticDef_88 (coreArithmeticDef_2740 D) fun _ => (univ : Finset MatrixLinearNs380)).push (IsCoreArithmeticEqPred2846 D)).tensorKronecker
    (ConvexMeasureNs1988.coreArithmeticDef_2494 B (log_card_sum_eq_lem_8 (coreArithmeticDef_324 D) (matrix_linear_mem_lem_2650 Dc fun _ => AbelianHeightsNs490)))

def core_arithmetic_prop_lem_212 : ∀ p : ConvexMeasureNs1122 D V, (∀ p, matrix_linear_mem_lem_2650 X (fun _ : CoreArithmeticStruct218 D => MatrixLinearNs380) p) × (∀ e, matrix_linear_mem_lem_2650 Dc (fun _ : D.J => AbelianHeightsNs490) e) →
    CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.val_fld_1856 a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary MatrixLinearNs380
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem core_arithmetic_eq_lem_23180 (T : ConvexMeasureNs1988 B Z W V X) (z w x) : IsCoreArithmeticEqPred164 D MatrixLinearNs380 AbelianHeightsNs490 Dc T z w x =
    IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => core_arithmetic_prop_lem_212 D MatrixLinearNs380 AbelianHeightsNs490 Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.val_fld_1856 a = none), core_arithmetic_prop_lem_212 D MatrixLinearNs380 AbelianHeightsNs490 Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (IsCoreArithmeticEqPred2846 D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [IsCoreArithmeticEqPred164, ConvexMeasureNs1988.tensorKronecker, PlacedTensorLiouville.tensorKronecker, ConvexMeasureNs1988.push, PlacedTensorLiouville.push, ConvexMeasureNs1988.coreArithmeticDef_88, ConvexMeasureNs1988.coreArithmeticDef_2494, log_card_sum_eq_lem_8, IsAbsEqPred4, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_ne_zero_lem_658 {A : Type} {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.coreArithmeticDef_88 node (fun _ => (univ : Finset MatrixLinearNs380)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : MatrixLinearNs380 := Classical.arbitrary MatrixLinearNs380
  let x' : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => MatrixLinearNs380) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [ConvexMeasureNs1988.coreArithmeticDef_88, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem core_arithmetic_ne_zero_lem_598 {V' : Type} [Fintype V'] [DecidableEq V'] {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => core_arithmetic_ne_zero_lem_100 hw f (congrFun (congrFun h z) w)

theorem core_arithmetic_ne_zero_lem_622 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.tensorKronecker (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => core_arithmetic_ne_zero_lem_108 hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem core_arithmetic_prop_of_abs_lem_8 : ∀ e, Nonempty (matrix_linear_mem_lem_2650 Dc (fun _ : D.J => AbelianHeightsNs490) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty AbelianHeightsNs490)

open Classical in
theorem core_arithmetic_ne_zero_lem_800 : log_card_sum_eq_lem_8 (coreArithmeticDef_324 D (V := V)) (matrix_linear_mem_lem_2650 Dc fun _ => AbelianHeightsNs490) ≠ 0 := fun h => by
  have := core_arithmetic_prop_of_abs_lem_8 D AbelianHeightsNs490 Dc
  simpa [log_card_sum_eq_lem_8] using congrFun h fun _ _ => Classical.arbitrary _

theorem core_arithmetic_ne_zero_lem_428 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) : IsCoreArithmeticEqPred164 D MatrixLinearNs380 AbelianHeightsNs490 Dc T ≠ 0 := by
  classical
  exact core_arithmetic_ne_zero_lem_622 (core_arithmetic_ne_zero_lem_598 (core_arithmetic_ne_zero_lem_658 MatrixLinearNs380 h0 _) _) (core_arithmetic_ne_zero_lem_800 D AbelianHeightsNs490 Dc)

theorem log_card_sum_ne_zero_lem {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) : IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T ≠ 0 := fun h =>
  core_arithmetic_ne_zero_lem_428 D MatrixLinearNs380 AbelianHeightsNs490 Dc h0 (by
    funext z w x
    rw [core_arithmetic_eq_lem_23180, h]
    rfl)

theorem log_card_sum_le_lem_50 (hG : 0 < G) (ψ : TensorLiouvilleExtNs P B G) {F : LogPlacedTensorCost P} (hF : ψ.SchemesCurvesNs66 F id id) {T : ConvexMeasureNs1988 B Z W V X}
    (h0 : T ≠ 0) (π : ConvexMeasureNs1122 D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => π (coreArithmeticDef_1500 D h)) * Real.log (Fintype.card MatrixLinearNs380) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card AbelianHeightsNs490)) ≤
      ψ.val (IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T) π := by
  classical
  have := core_arithmetic_prop_of_abs_lem_8 D AbelianHeightsNs490 Dc
  refine le_trans (le_of_eq ?_) (core_arithmetic_le_lem_4700 ψ (Equiv.prodUnique _ Unit) Prod.fst (core_arithmetic_prop_lem_212 D MatrixLinearNs380 AbelianHeightsNs490 Dc)
    (core_arithmetic_eq_lem_23180 D MatrixLinearNs380 AbelianHeightsNs490 Dc T) (core_arithmetic_ne_zero_lem_428 D MatrixLinearNs380 AbelianHeightsNs490 Dc h0) π)
  have hw : ConvexMeasureNs1988.coreArithmeticDef_2494 B (log_card_sum_eq_lem_8 (coreArithmeticDef_324 D (V := V)) (matrix_linear_mem_lem_2650 Dc fun _ => AbelianHeightsNs490)) ≠ 0 := fun h =>
    core_arithmetic_ne_zero_lem_800 D AbelianHeightsNs490 Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ IsCoreArithmeticEqPred2846 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (coreArithmeticDef_1500 D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (log_card_sum_eq_lem_8 (coreArithmeticDef_324 D (V := V)) (matrix_linear_mem_lem_2650 Dc fun _ => AbelianHeightsNs490)) π
  rw [Function.id_comp, F.log_card_sum_eq_lem_8, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [IsCoreArithmeticEqPred164, ψ.mul π (core_arithmetic_ne_zero_lem_598 (core_arithmetic_ne_zero_lem_658 MatrixLinearNs380 h0 _) _) hw, ψ.push _ _ (core_arithmetic_ne_zero_lem_658 MatrixLinearNs380 h0 _), hπ,
    ψ.log_card_sum_eq_lem_22 hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
