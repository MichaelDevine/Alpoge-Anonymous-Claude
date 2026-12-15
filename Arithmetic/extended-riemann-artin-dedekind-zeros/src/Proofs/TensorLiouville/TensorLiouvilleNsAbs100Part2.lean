module

public import Proofs.TensorLiouville.TensorLiouvilleNsTensorLiouville8Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48Part2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.TensorLiouvilleNs

variable {Q X A B : Type}

def absDef_100 [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def coreArithmeticDef_60 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => absDef_100 0 1 2 3
  | false => absDef_100 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem tensor_liouville_eq_lem_554 (a b c d : Fin 4) : Integral (absDef_100 (Q := Q) a b c d) := fun x => by
  unfold absDef_100; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem tensor_liouville_prop_lem_206 [Nonempty Q] (F : LogPlacedTensorCost (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (core_arithmetic_eq_lem_4396 (absDef_100 (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : CoreArithmeticNs1324 (absDef_100 (Q := Q) a b c d)
      (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Q) {a, b}) (core_arithmetic_prop_lem_1934 (A := Q) {c, d})) :=
    ⟨CoreArithmeticNs1646.sub' (fun _ x => (x, x)) fun x => by grind [absDef_100, tensorKronecker, core_arithmetic_prop_lem_1934],
      CoreArithmeticNs1646.sub' (fun v z => cond (r v) z.1 z.2) fun z => by grind [absDef_100, tensorKronecker, core_arithmetic_prop_lem_1934]⟩
  rw [F.congr hE, F.mul _ _ _ (core_arithmetic_ne_zero_lem_664 _) (core_arithmetic_ne_zero_lem_664 _), F.tensor_liouville_prop_lem_76, F.tensor_liouville_prop_lem_76,
    add_mul]
  rfl

theorem tensor_liouville_prop_lem_92 [Nonempty Q] {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) :
    CoreArithmeticNs2010 O (absDef_100 (Q := Q) 0 2 1 3) (sum_eq_of_has_deriv_lem (coreArithmeticDef_60 (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : coreArithmeticDef_60 (Q := Q) true ≠ 0 := fun h => by simpa [coreArithmeticDef_60, absDef_100] using congrFun h fun _ => q
  refine CoreArithmeticNs2010.core_arithmetic_prop_lem_2846 (Integral.sum_eq_of_has_deriv_lem fun i => by cases i <;> exact tensor_liouville_eq_lem_554 (Q := Q) _ _ _ _)
    ((CoreArithmeticNs1646.sum_eq_lem_510 (coreArithmeticDef_60 (Q := Q)) true).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 hs) fun F hF => ?_
  have hle := not_lt.1 fun hlt => h ⟨F, hF, hlt⟩
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [tensor_liouville_prop_lem_206 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 diff_on_diff_exists_lem_8).trans
      ((tensor_liouville_prop_lem_206 F ![true, true, false, false] (by decide)).symm.trans_le
        (F.tensor_liouville_le_lem_38 coreArithmeticDef_60 id true))
  · exact (mul_le_mul_of_nonneg_right h1 diff_on_diff_exists_lem_8).trans
      ((tensor_liouville_prop_lem_206 F ![true, false, false, true] (by decide)).symm.trans_le
        (F.tensor_liouville_le_lem_38 coreArithmeticDef_60 id false))

end

theorem tensor_liouville_eq_of_sum_lem_10 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    tensorLiouvilleDef_120 A (tensorPower l (sum_eq_of_has_deriv_lem T)) =
      ∑ ω : Fin l → ι, tensorLiouvilleDef_120 (fun v x y => A v x fun k => ⟨ω k, y k⟩) (sum_eq_lem_390 fun k => T (ω k)) := by
  have h_eq_hyp_6708 : tensorPower l (sum_eq_of_has_deriv_lem T) =
      ∑ ω : Fin l → ι, sum_eq_lem_390 (X := fun _ v => Σ i, W i v) fun k => IsSumEqPred8 T (ω k) := by
    funext z
    simp only [tensorPower, sum_eq_lem_390, sum_eq_lem_1718, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [h_eq_hyp_6708, sum_mem_lem_1684]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [core_arithmetic_eq_of_inj_lem_18 A (fun v (y : ∀ k, W (ω k) v) k => (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy => funext fun k => by simpa using congrFun hy k) fun z hz v => ?_]
  · simp only [sum_eq_lem_390, core_arithmetic_eq_lem_8446]; rfl
  · rw [sum_eq_lem_390, Finset.prod_ne_zero_iff] at hz
    choose y hy using fun k => core_arithmetic_mem_lem_684 (hz k (Finset.mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  absDef_100 0 1 2 3 (fun v => (z v).1) * absDef_100 0 3 1 2 fun v => (z v).2

theorem tensor_liouville_prop_lem_138 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    IsTensorLiouvillePropPred8 (X := fun _ => X) T ring x = sumDef_16 (fun v x i k => T v x (i, k)) x := by
  rw [IsTensorLiouvillePropPred8, sum_prod_eq_of_inj_lem_6 _ _ x
    (fun p : A × A × B × B => ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h => ?_) fun y _ hy => ?_]
  · simp [ring, absDef_100, sumDef_16, Fintype.sum_prod_type, Fin.prod_univ_four, mul_assoc]
  · simp_all [funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, absDef_100, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem prod_mem_lem_64 {K : Type} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, absDef_100 a b c d (fun v => z v k) = absDef_100 (Q := K → Q) a b c d z := by
  simp [absDef_100, Finset.prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
theorem tensor_liouville_prop_lem_52 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    sum_eq_lem_390 (X := fun _ _ => Q) (fun k => coreArithmeticDef_60 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  rw [sum_eq_lem_390, ← Fintype.prod_subtype_mul_prod_subtype (fun k => ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← prod_mem_lem_64]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · simp only [k.2, coreArithmeticDef_60]
  · simp only [Bool.eq_false_iff.2 k.2, coreArithmeticDef_60]

theorem tensor_liouville_exists_of_card_lem (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, TensorLiouvilleNs170 (L * l) f ∧ ∀ x,
      IsTensorLiouvillePropPred8 (X := fun _ => X) T (sum_eq_lem_390 (X := fun _ _ => Q) fun k => coreArithmeticDef_60 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ : Fin l => Q)
  refine ⟨sumDef_16 fun v x i k => T v x (e.symm (i, k)),
    tensor_liouville_prop_of_card_lem_2 _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k => ω k = true)]
  · rw [← tensor_liouville_prop_lem_138 (fun v x w => T v x (e.symm w)) x]
    simp only [IsTensorLiouvillePropPred8, tensorLiouvilleDef_120]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun y => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, tensor_liouville_prop_lem_52] <;> rfl

theorem tensor_liouville_prop_of_card_lem_6 (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : TensorLiouvilleNs62 θ acc J (tensorPower l (absDef_100 (Q := Q) 0 2 1 3)) (tensorPower l (sum_eq_of_has_deriv_lem (coreArithmeticDef_60 (Q := Q))))) :
    TensorLiouvilleNs28 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) =>
    tensor_liouville_exists_of_card_lem (X := Fin l → Q) hQ p.2 fun v x y => A p.1 v x fun k => ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p => hh p.1, Z, by simp, hf, fun x => ?_⟩
  have hS : ((tensorPower l (absDef_100 (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (tensorLiouvilleDef_8 x : ℝ) := by
    rw [tensorPower, prod_mem_lem_64]
    simp only [absDef_100, tensorLiouvilleDef_8]; split_ifs <;> simp_all
  have hT : ∀ j, IsTensorLiouvillePropPred8 (A j) (tensorPower l (sum_eq_of_has_deriv_lem (coreArithmeticDef_60 (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j => by
    rw [IsTensorLiouvillePropPred8, tensor_liouville_eq_of_sum_lem_10, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ω _ => hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, Finset.sum_div] using hA x

end PlacedTensorLiouville.ExpanderPlaquetteDuality.TensorLiouvilleNs
