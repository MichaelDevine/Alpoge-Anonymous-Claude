module

public import Proofs.TensorLiouville.CoreArithmeticNs3704CoreArithmeticNe
public import Foundations.TensorSpectrum.ConePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704

structure ConvexMeasureNs4 (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [zmodDef_224 : Fintype Z]
  [val_fld_4778 : Fintype W]
  [val_fld_646 : Fintype V]
  [val_fld_830 : DecidableEq V]
  [prop_fld_1054 : ∀ v, Fintype (X v)]
  T : ConvexMeasureNs1988 B Z W V X
  y : V → P

attribute [instance] ConvexMeasureNs4.zmodDef_224 ConvexMeasureNs4.val_fld_4778 ConvexMeasureNs4.val_fld_646 ConvexMeasureNs4.val_fld_830 ConvexMeasureNs4.prop_fld_1054

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem core_arithmetic_eq_lem_24106 [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) :
    TensorLiouvilleNs146 (matrix_eq_lem_1402 B c) y (matrix_eq_lem_1402 B c') y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := p) fun _ _ _ _ _ _ => rfl) fun _ _ _ => ?_
  simp [matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494, coreArithmeticDef_502, h]

namespace ConvexMeasureNs4

instance : Mul (ConvexMeasureNs4 P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, matrix_linear_mem_lem_2650 S.X T.X, IsCoreArithmeticIffPred76 S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (ConvexMeasureNs4 P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, matrix_eq_lem_1402 B 1, Empty.elim⟩⟩

abbrev linear_recurrence_eq_of_computable_lem (S : ConvexMeasureNs4 P B) (T : ConvexMeasureNs1988 B S.Z S.W S.V S.X) : ConvexMeasureNs4 P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : ConvexMeasureNs4 P B) : Prop := TensorLiouvilleNs146 S.T S.y T.T T.y

def size (S : ConvexMeasureNs4 P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : ConvexMeasureNs4 P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := TensorLiouvilleNs146.trans h h'
theorem Le.polynomial_rings_eq_lem_82 (h : S.Le T) (U : ConvexMeasureNs4 P B) : (U * S).Le (U * T) := TensorLiouvilleNs146.abs_eq_lem_612 h
theorem core_arithmetic_eq_lem_3746 (S T : ConvexMeasureNs4 P B) : (S * T).Le (T * S) := TensorLiouvilleNs146.core_arithmetic_eq_lem_25006
theorem Le.core_arithmetic_eq_lem_72 (h : S.Le T) (U : ConvexMeasureNs4 P B) : (S * U).Le (T * U) := TensorLiouvilleNs146.core_arithmetic_prop_lem_688 h

theorem core_arithmetic_eq_lem_5676 (S T U : ConvexMeasureNs4 P B) : (S * T * U).Le (S * (T * U)) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => core_arithmetic_exists_of_log_surj_lem (fun v => a (.inl (.inl v)))
      (core_arithmetic_exists_of_log_surj_lem (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem abs_lt_lem_324 (S T U : ConvexMeasureNs4 P B) : (S * (T * U)).Le (S * T * U) :=
  (core_arithmetic_eq_lem_3746 S _).trans <| (core_arithmetic_eq_lem_5676 T U S).trans <| (core_arithmetic_eq_lem_3746 T _).trans <|
    (core_arithmetic_eq_lem_5676 U S T).trans (core_arithmetic_eq_lem_3746 U _)

theorem core_arithmetic_eq_lem_9008 (S T U : ConvexMeasureNs4 P B) : (S * (T * U)).Le (T * (S * U)) :=
  (abs_lt_lem_324 S T U).trans <| ((core_arithmetic_eq_lem_3746 S T).core_arithmetic_eq_lem_72 U).trans (core_arithmetic_eq_lem_5676 T S U)

theorem core_arithmetic_eq_lem_10020 (S : ConvexMeasureNs4 P B) : (S * 1).Le S :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem core_arithmetic_eq_lem_10558 (S : ConvexMeasureNs4 P B) : S.Le (S * 1) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _).symm (·, ()) (g := fun a => core_arithmetic_exists_of_log_surj_lem a fun _ => ())
    (fun v _ _ H => by rcases v with v | v; exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem core_arithmetic_eq_lem_14164 (S : ConvexMeasureNs4 P B) : (1 * S).Le S := (core_arithmetic_eq_lem_3746 1 S).trans (core_arithmetic_eq_lem_10020 S)
theorem core_arithmetic_eq_lem_8512 (S : ConvexMeasureNs4 P B) : S.Le (1 * S) := (core_arithmetic_eq_lem_10558 S).trans (core_arithmetic_eq_lem_3746 S 1)

theorem core_arithmetic_ne_zero_lem_636 [Nonempty P] (S : ConvexMeasureNs4 P B) (i c) : (S.linear_recurrence_eq_of_computable_lem (wittSubspaceDef_20 i c)).Le 1 :=
  (tensor_liouville_prop_lem_136 i c S.y Empty.elim).trans (core_arithmetic_eq_lem_24106 c one_ne_zero _)

theorem matrix_linear_le_lem_14 [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 h
  exact (core_arithmetic_eq_lem_24106 1 hx _).trans (tensor_liouville_prop_lem_146 _ _ _ z w x)

end ConvexMeasureNs4

structure CoreArithmeticNs206 (f : ConvexMeasureNs4 P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : ConvexMeasureNs4 P B) (T T' : ConvexMeasureNs1988 B S.Z S.W S.V S.X),
    f (S.linear_recurrence_eq_of_computable_lem (T + T')) ≤ f (S.linear_recurrence_eq_of_computable_lem T) + f (S.linear_recurrence_eq_of_computable_lem T')

theorem CoreArithmeticNs206.congr {f : ConvexMeasureNs4 P B → ℝ} (h : CoreArithmeticNs206 f) {S T : ConvexMeasureNs4 P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem CoreArithmeticNs206.abelian_heights_le_lem_18 [Nonempty P] {f : ConvexMeasureNs4 P B → ℝ} (h : CoreArithmeticNs206 f) (S : ConvexMeasureNs4 P B) :
    f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.linear_recurrence_eq_of_computable_lem (∑ i ∈ s, wittSubspaceDef_20 i (S.T i.1 i.2.1 i.2.2))) ≤ (s.card + 1) * f 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.mono (S.linear_recurrence_eq_of_computable_lem 0) 1 TensorLiouvilleNs146.mvpoly_poly_eq_lem_20
    | insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have := h.add S (wittSubspaceDef_20 a (S.T a.1 a.2.1 a.2.2)) (∑ i ∈ s, wittSubspaceDef_20 i (S.T i.1 i.2.1 i.2.2))
      have := h.mono _ _ (ConvexMeasureNs4.core_arithmetic_ne_zero_lem_636 S a (S.T a.1 a.2.1 a.2.2))
      push_cast
      linarith
  have := key univ
  rw [← sum_eq_lem_1278 S.T, card_univ] at this
  exact this

theorem matrix_linear_le_lem_2090 [Nonempty P] :
    TensorSpectrum.Cone (fun S : ConvexMeasureNs4 P B => (S.size + 1 : ℝ)) {f | CoreArithmeticNs206 f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : CoreArithmeticNs206 g) => hg.nonneg S) hf,
      fun S T h => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : CoreArithmeticNs206 g) => hg.mono S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : CoreArithmeticNs206 g) => hg.add S T T') hf⟩
  add f (hf : CoreArithmeticNs206 f) g (hg : CoreArithmeticNs206 g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : CoreArithmeticNs206 f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : CoreArithmeticNs206 f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.polynomial_rings_eq_lem_82 S),
    fun U T T' => by
      have e : IsCoreArithmeticIffPred76 S.T (T + T') = IsCoreArithmeticIffPred76 S.T T + IsCoreArithmeticIffPred76 S.T T' := by
        funext z w x; simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, Pi.add_apply, mul_add]
      have := hf.add (S * U) (IsCoreArithmeticIffPred76 S.T T) (IsCoreArithmeticIffPred76 S.T T')
      rw [← e] at this
      exact this⟩
  comm f (hf : CoreArithmeticNs206 f) S T U := hf.congr (ConvexMeasureNs4.core_arithmetic_eq_lem_9008 S T U) (ConvexMeasureNs4.core_arithmetic_eq_lem_9008 T S U)
  one f (hf : CoreArithmeticNs206 f) S := hf.congr (ConvexMeasureNs4.core_arithmetic_eq_lem_10020 S) (ConvexMeasureNs4.core_arithmetic_eq_lem_10558 S)
  IsMvpolyPolyCardExistsPred10 f (hf : CoreArithmeticNs206 f) U := ⟨hf.nonneg U, hf.abelian_heights_le_lem_18 U⟩

theorem log_ne_zero_lem_2 [Nonempty P] {G : ℝ} (hG : 0 < G) {g : ConvexMeasureNs4 P B → ℝ} (h : CoreArithmeticNs206 g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : TensorLiouvilleExtNs P B G, ∀ S : ConvexMeasureNs4 P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have polynomial_rings_le_lem_1492 : ∀ S : ConvexMeasureNs4 P B, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.mono _ _ (ConvexMeasureNs4.matrix_linear_le_lem_14 hS)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ConvexMeasureNs4 P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S : ConvexMeasureNs4 P B, S.T ≠ 0 → v S = G * Real.log (g S) := fun S hS =>
    (core_arithmetic_eq_lem_15176 S).trans (if_neg hS)
  have IsAbsExistsPred156 : ∀ S T : ConvexMeasureNs4 P B, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 hST hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_pos.trans_le (polynomial_rings_le_lem_1492 S hS)) (h.mono _ _ hST)) hG.le
  have abs_ne_zero_lem_124 : ∀ S T : ConvexMeasureNs4 P B, S.Le T → T.Le S → T.T ≠ 0 → v S = v T := fun S T h2 h3 hT =>
    le_antisymm (IsAbsExistsPred156 S T h2 (TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 h3 hT)) (IsAbsExistsPred156 T S h3 hT)
  have polynomial_rings_eq_lem_7108 : ∀ S U R : ConvexMeasureNs4 P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 h3 (core_arithmetic_ne_zero_lem_356 hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (zero_lt_one.trans_le (polynomial_rings_le_lem_1492 S hS)).ne' (zero_lt_one.trans_le (polynomial_rings_le_lem_1492 U hU)).ne',
      mul_add]
  have ex : ∀ S : ConvexMeasureNs4 P B, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (polynomial_rings_le_lem_1492 S hS))]
  refine ⟨{ val := fun T y => v ⟨_, _, _, _, T, y⟩
            zero := fun _ => (core_arithmetic_eq_lem_15176 _).trans (if_pos rfl)
            res := fun _ hST hS => IsAbsExistsPred156 _ _ (TensorLiouvilleNs146.core_arithmetic_eq_lem_18900 hST) hS
            step := fun _ hST hS => IsAbsExistsPred156 _ _ (TensorLiouvilleNs146.core_arithmetic_eq_lem_22936 hST) hS
            mul := fun y hS hT => polynomial_rings_eq_lem_7108 _ _ _ (tensor_liouville_prop_lem_56 _ _ y) (tensor_liouville_prop_lem_174 _ _ y) hS hT
            push := fun f T y hT => by apply abs_ne_zero_lem_124; exacts [tensor_liouville_eq_lem_66 f T y, tensor_liouville_prop_lem_10 f T y, hT]
            matrix_linear_prop_lem_2592 := ?one, add := ?add }, vS⟩
  case one =>
    intro V X _ _ _ T y hy
    beta_reduce
    by_cases h0 : ConvexMeasureNs1988.coreArithmeticDef_2494 B T = 0
    · exact (core_arithmetic_eq_lem_15176 _).trans (if_pos h0)
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨v₀⟩ => ⟨y v₀, (hy · v₀)⟩
    have hle := (h.mono ⟨_, _, _, _, ConvexMeasureNs1988.coreArithmeticDef_2494 B T, y⟩ 1 (TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = (∏ _ : B, (1 : ℚ)) * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp [Fintype.sum_unique])).trans_eq h1
    rw [vS _ h0, le_antisymm hle (polynomial_rings_le_lem_1492 _ h0), Real.log_one, mul_zero]
  case add =>
    intro Z W V X _ _ _ _ _ S T y hS hT hST
    beta_reduce
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
