module

public import Proofs.TensorLiouville.TensorLiouvilleNsTensorLiouville8
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.TensorLiouvilleNs

variable {Q X A B : Type}

def absDef_100 [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def coreArithmeticDef_60 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => absDef_100 0 1 2 3
  | false => absDef_100 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem tensor_liouville_eq_lem_554 (a b c d : Fin 4) : Integral (absDef_100 (Q := Q) a b c d) := fun x => by
  unfold absDef_100
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem tensor_liouville_prop_lem_206 [Nonempty Q] (F : LogPlacedTensorCost (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (core_arithmetic_eq_lem_4396 (absDef_100 (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : CoreArithmeticNs1324 (absDef_100 (Q := Q) a b c d) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Q) {a, b}) (core_arithmetic_prop_lem_1934 (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), core_arithmetic_prop_lem_1934 {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [core_arithmetic_prop_lem_1934, h]
    refine ⟨CoreArithmeticNs1646.sub' (fun _ x => (x, x)) fun x => ?_, CoreArithmeticNs1646.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [absDef_100, tensorKronecker, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (core_arithmetic_ne_zero_lem_664 _) (core_arithmetic_ne_zero_lem_664 _), F.tensor_liouville_prop_lem_76, F.tensor_liouville_prop_lem_76, add_mul]
  rfl

theorem tensor_liouville_prop_lem_92 [Nonempty Q] {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) :
    CoreArithmeticNs2010 O (absDef_100 (Q := Q) 0 2 1 3) (sum_eq_of_has_deriv_lem (coreArithmeticDef_60 (Q := Q))) := by
  have coeff_ne_zero_of_val_lem : coreArithmeticDef_60 (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [coreArithmeticDef_60, absDef_100]⟩
  refine CoreArithmeticNs2010.core_arithmetic_prop_lem_2846 (Integral.sum_eq_of_has_deriv_lem fun i => by cases i <;> exact tensor_liouville_eq_lem_554 _ _ _ _)
    ((CoreArithmeticNs1646.sum_eq_lem_510 _ true).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 coeff_ne_zero_of_val_lem) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have diff_on_diff_exists_lem_8 := Real.log_natCast_nonneg (Fintype.card Q)
  rw [tensor_liouville_prop_lem_206 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.tensor_liouville_le_lem_38 _ id true)
    rw [coreArithmeticDef_60, tensor_liouville_prop_lem_206 F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.tensor_liouville_le_lem_38 _ id false)
    rw [coreArithmeticDef_60, tensor_liouville_prop_lem_206 F ![true, false, false, true] (by decide)]
    gcongr

end

theorem tensor_liouville_eq_of_sum_lem_10 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    tensorLiouvilleDef_120 A (tensorPower l (sum_eq_of_has_deriv_lem T)) =
      ∑ ω : Fin l → ι, tensorLiouvilleDef_120 (fun v x y => A v x fun k => ⟨ω k, y k⟩) (sum_eq_lem_390 fun k => T (ω k)) := by
  have h : tensorPower l (sum_eq_of_has_deriv_lem T) = ∑ ω : Fin l → ι, sum_eq_lem_390 fun k => IsSumEqPred8 T (ω k) := funext fun z => by
    simp only [tensorPower, sum_eq_lem_390, sum_eq_lem_1718, Finset.sum_apply, Fintype.prod_sum]
  rw [h, sum_mem_lem_1684]
  refine sum_congr rfl fun ω _ => ?_
  rw [core_arithmetic_eq_of_inj_lem_18 (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [sum_eq_lem_390, core_arithmetic_eq_lem_8446]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => core_arithmetic_mem_lem_684 (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  absDef_100 0 1 2 3 (fun v => (z v).1) * absDef_100 0 3 1 2 fun v => (z v).2

theorem tensor_liouville_prop_lem_138 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : IsTensorLiouvillePropPred8 (X := fun _ => X) T ring x = sumDef_16 (fun v x i k => T v x (i, k)) x := by
  rw [IsTensorLiouvillePropPred8, sum_prod_eq_of_inj_lem_6 _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [sumDef_16, Fintype.sum_prod_type, Fin.prod_univ_four, ring, absDef_100]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, absDef_100, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem tensor_liouville_prop_lem_52 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    sum_eq_lem_390 (X := fun _ _ => Q) (fun k => coreArithmeticDef_60 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      absDef_100 a b c d y = ∏ k, absDef_100 a b c d fun v => y v k := fun a b c d y => by
    simp only [absDef_100, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [sum_eq_lem_390, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem tensor_liouville_exists_of_card_lem (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, TensorLiouvilleNs170 (L * l) f ∧ ∀ x,
      IsTensorLiouvillePropPred8 (X := fun _ => X) T (sum_eq_lem_390 (X := fun _ _ => Q) fun k => coreArithmeticDef_60 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨sumDef_16 fun v x i k => T v x (e.symm (i, k)), tensor_liouville_prop_of_card_lem_2 _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← tensor_liouville_prop_lem_138 fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [tensor_liouville_prop_lem_52, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem tensor_liouville_prop_of_card_lem_6 (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : TensorLiouvilleNs62 θ acc J (tensorPower l (absDef_100 (Q := Q) 0 2 1 3)) (tensorPower l (sum_eq_of_has_deriv_lem (coreArithmeticDef_60 (Q := Q))))) :
    TensorLiouvilleNs28 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf zmodDef_48 using fun (j : Fin J) (ω : Fin l → Bool) =>
    tensor_liouville_exists_of_card_lem hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : tensorPower l (absDef_100 (Q := Q) 0 2 1 3) x = tensorLiouvilleDef_8 x := by
    simp only [tensorPower, absDef_100, tensorLiouvilleDef_8, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, IsTensorLiouvillePropPred8 (T j) (tensorPower l (sum_eq_of_has_deriv_lem (coreArithmeticDef_60 (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [IsTensorLiouvillePropPred8, tensor_liouville_eq_of_sum_lem_10, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => zmodDef_48 j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end PlacedTensorLiouville.ExpanderPlaquetteDuality.TensorLiouvilleNs
