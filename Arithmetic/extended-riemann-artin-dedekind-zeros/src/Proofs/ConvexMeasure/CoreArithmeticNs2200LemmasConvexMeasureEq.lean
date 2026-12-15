module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

section Lemmas

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ']
  [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_eq_lem_890 {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : towerBound → Box fun a : σ' => q (d (Sum.inl a))} (hX : MatrixLinearNs1134 X) :
    ∃ U : towerBound → Box (fun b : σ'' => q (d (Sum.inr b))), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  obtain ⟨U, hU, hind⟩ := sum_eq_zero_of_submodule_card_lem (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  exact ⟨U, convex_measure_iff_lem_102.2 ⟨hX, hU, hind.symm⟩⟩

private theorem convex_measure_prop_lem_240 {q : σ → ℕ} [∀ α, NeZero (q α)] {y y' : ConvexMeasureNs1988 w (Box q)} {e : ℝ}
    (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs (IsZmodZmodPropPred18 d y) (IsZmodZmodPropPred18 d y') e := by
  intro X hX
  obtain ⟨U, hU⟩ := convex_measure_eq_lem_890 d hX
  have hV : MatrixLinearNs1134 fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) := convex_measure_eq_lem_5558 (convex_measure_prop_lem_436 d) _ hU
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  show dist ((push _).Y X) ((push _).Y X) ≤ e
  rw [matrix_linear_eq_lem_12342 _ X U hU, matrix_linear_eq_lem_12342 _ X U hU]
  exact (CoreArithmeticNs24.core_arithmetic_le_lem_4532 _ _ _).trans (h _ hV)

private theorem convex_measure_eq_of_zmod_lem_182 {q : σ → ℕ} [∀ α, NeZero (q α)] (F : ∀ α, ConvexMeasureNs1988 w (ZMod (q α)))
    (X : towerBound → Box fun a : σ' => q (d (Sum.inl a))) (hX : MatrixLinearNs1134 X) :
    (IsZmodZmodPropPred18 d (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU⟩ := convex_measure_eq_lem_890 d hX
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have h_le_hyp_10292 := convex_measure_iff_lem_102.1 hU
  set V : towerBound → Box q := fun o => convexMeasureDef_778 d (mvpoly_poly_eq_lem_28 X U o) with h_step_hyp_56340
  have hV : MatrixLinearNs1134 V := convex_measure_eq_lem_5558 (convex_measure_prop_lem_436 d) _ hU
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 fun ω α => V ω α from hV)
  have h_le_hyp_15204 : ∀ a, (fun o => V o (d (Sum.inl a))) = fun o => X o a := by
    intro a; funext o; simp [h_step_hyp_56340, convexMeasureDef_778, mvpoly_poly_eq_lem_28]
  have h_step_hyp_41072 : ∀ b, (fun o => V o (d (Sum.inr b))) = fun o => U o b := by
    intro b; funext o; simp [h_step_hyp_56340, convexMeasureDef_778, mvpoly_poly_eq_lem_28]
  set x : σ → w.A.M.F := fun α => (F α).Y fun o => V o α with h_step_hyp_6264
  have h_step_hyp_16150 : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (fun o => V o α) (x α) := fun α =>
    ⟨convex_measure_mem_lem_406 w.A.prod ((F α).mean _ (IsConvexMeasureExistsPred82 α)), (F α).fix _ (IsConvexMeasureExistsPred82 α)⟩
  obtain ⟨K, hK, hxK, hKN⟩ := convex_measure_mem_lem_294 h_step_hyp_26658 h_step_hyp_16150
  let eK : σ' ↪ σ := ⟨fun a => d (Sum.inl a), fun a b h => Sum.inl_injective (d.injective h)⟩
  let coreArithmeticDef_430 : σ'' ↪ σ := ⟨fun b => d (Sum.inr b), fun a b h => Sum.inr_injective (d.injective h)⟩
  have huniv : (Finset.univ : Finset σ) = Finset.univ.map eK ∪ Finset.univ.map coreArithmeticDef_430 := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Finset.univ.map eK) (Finset.univ.map coreArithmeticDef_430) := by
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact Sum.inr_ne_inl (d.injective hb)
  have hsplit : core_arithmetic_prop_lem_1546 Finset.univ x =
      core_arithmetic_prop_lem_1546 Finset.univ (fun a => x (d (Sum.inl a))) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun b => x (d (Sum.inr b))) := by
    rw [huniv, core_arithmetic_eq_of_disjoint_lem_2 hK hdisj (fun i _ => hxK i), core_arithmetic_eq_lem_23300 hK eK _ (fun i _ => hxK i),
      core_arithmetic_eq_lem_23300 hK coreArithmeticDef_430 _ (fun i _ => hxK i)]
    rfl
  have hA : ∀ a, x (d (Sum.inl a)) = (F (d (Sum.inl a))).Y fun o => X o a := by
    intro a; simp only [h_step_hyp_6264]; rw [h_le_hyp_15204 a]
  have hB : ∀ b, x (d (Sum.inr b)) = (F (d (Sum.inr b))).Y fun o => U o b := by
    intro b; simp only [h_step_hyp_6264]; rw [h_step_hyp_41072 b]
  have h_step_hyp_17556 : ConvexMeasureConeNs2 X (core_arithmetic_prop_lem_1546 Finset.univ fun a => x (d (Sum.inl a))) := by
    refine (closed_abs_eq_lem_2 X).1.core_arithmetic_prop_lem_1546 fun a _ => ?_
    have hu : MatrixLinearNs1134 fun o => X o a := by have := IsConvexMeasureExistsPred82 (d (Sum.inl a)); rwa [h_le_hyp_15204 a] at this
    rw [hA a]
    exact ConvexMeasureConeNs2.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have h_step_hyp_38618 : ConvexMeasureConeNs2 U (core_arithmetic_prop_lem_1546 Finset.univ fun b => x (d (Sum.inr b))) := by
    refine (closed_abs_eq_lem_2 U).1.core_arithmetic_prop_lem_1546 fun b _ => ?_
    have hu : MatrixLinearNs1134 fun o => U o b := by have := IsConvexMeasureExistsPred82 (d (Sum.inr b)); rwa [h_step_hyp_41072 b] at this
    rw [hB b]
    exact ConvexMeasureConeNs2.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hNB : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun b => x (d (Sum.inr b))) :=
    hKN _ (core_arithmetic_mem_lem_690 hK _ fun b _ => hxK _)
  have h_step_hyp_31246 : (IsZmodZmodPropPred18 d (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X = absDef_484 X (core_arithmetic_prop_lem_1546 Finset.univ x) := by
    show (push _).Y X = _
    rw [matrix_linear_eq_lem_12342 _ X U hU]
    rfl
  rw [h_step_hyp_31246, hsplit, convex_measure_eq_lem_5090, convex_measure_eq_lem_982 h_le_hyp_10292.2.2.symm (fun ω ω' he => he) hNB h_step_hyp_38618 h_step_hyp_17556,
    ConvexMeasureNs506.convex_measure_le_lem_3762 h_step_hyp_17556]
  show _ = core_arithmetic_prop_lem_1546 Finset.univ _
  exact convex_measure_eq_lem_5068 fun a _ => hA a

private theorem convex_measure_eq_of_zmod_lem_618 {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] (F : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)))
    {y : ConvexMeasureNs1988 w (Box q)} {δ : ℝ} (h : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 F) y δ) :
    Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d (Sum.inl a))) (IsZmodZmodPropPred18 d y) δ := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have : Nonempty (Box fun b : σ'' => Q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  let coreArithmeticDef_482 : (Box fun a : σ' => Q (d (Sum.inl a))) × (Box fun b : σ'' => Q (d (Sum.inr b))) ≃ Box Q :=
    { toFun := convexMeasureDef_778 d
      invFun := fun V => (fun a => V (d (Sum.inl a)), fun b => V (d (Sum.inr b)))
      left_inv := fun p => by
        ext a
        · simp [convexMeasureDef_778]
        · simp [convexMeasureDef_778]
      right_inv := fun V => by
        funext α
        obtain ⟨i, rfl⟩ := d.surjective α
        rcases i with a | b <;> simp [convexMeasureDef_778] }
  have h1 := convex_measure_eq_lem_6596 h (convex_measure_prop_lem_436 d (q := q))
  have h2 := convex_measure_eq_lem_4032 h1 coreArithmeticDef_482
  have hb : ∀ r : Box fun a : σ' => q (d (Sum.inl a)),
      Function.Bijective fun a : Box (fun a : σ' => Q (d (Sum.inl a))) => IsZmodZmodEqPred20 a r := by
    intro r
    refine ⟨fun a b hab => ?_, fun c => ⟨fun α => c α - ((r α).val : ZMod _), ?_⟩⟩
    · funext α
      have := congrFun hab α
      simpa [IsZmodZmodEqPred20] using this
    · funext α
      simp [IsZmodZmodEqPred20]
  have h3 := convex_measure_prop_of_bij_lem_14 (h_step_hyp_41042 := IsZmodZmodEqPred20) hb (fun p r => by
    funext a
    simp [coreArithmeticDef_482, convexMeasureDef_778, IsZmodZmodEqPred20]) h2
  have hn : MatrixLinearExpansionNs (push (tensorLiouvilleDef_10 coreArithmeticDef_482 (PolynomialRingsNs52.convex_measure_eq_lem_4216 coreArithmeticDef_482) (ConvexMeasureNs1988.coreArithmeticDef_34 F))) (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d (Sum.inl a))) 0 := by
    intro X hX
    rw [show (push (tensorLiouvilleDef_10 coreArithmeticDef_482 (PolynomialRingsNs52.convex_measure_eq_lem_4216 coreArithmeticDef_482) (ConvexMeasureNs1988.coreArithmeticDef_34 F))).Y X = (IsZmodZmodPropPred18 d (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X from rfl,
      convex_measure_eq_of_zmod_lem_182 d F X hX, dist_self]
  have h4 := convex_measure_prop_lem_472 h3 hn
  rw [mul_zero, add_zero] at h4
  exact h4

private theorem convex_measure_prop_lem_648 {sc : CoreArithmeticNs3364} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {y : ConvexMeasureNs1988 w (Box q)} {δ : ℝ} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    (h_disjoint_hyp_26 : ∀ b, Nonempty (w.ConvexMeasureNs1206 sc (Q (d (Sum.inr b))) (p (d (Sum.inr b)))))
    (hA : ∀ J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α), Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) y δ)
    (IsContExistsPred12 : σ' → ℕ) [∀ a, NeZero (IsContExistsPred12 a)] (hQ : ∀ a, Q (d (Sum.inl a)) = IsContExistsPred12 a)
    (J' : ∀ a, w.ConvexMeasureNs1206 sc (IsContExistsPred12 a) (p (d (Sum.inl a)))) :
    Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J' a).toArtinGaloisNs814.toConvexMeasureNs1988) (IsZmodZmodPropPred18 d y) δ := by
  obtain rfl : (fun a => Q (d (Sum.inl a))) = IsContExistsPred12 := funext hQ
  let G : ∀ i : σ' ⊕ σ'', w.ConvexMeasureNs1206 sc (Q (d i)) (p (d i)) := fun i => match i with
    | Sum.inl a => J' a
    | Sum.inr b => Classical.choice (h_disjoint_hyp_26 b)
  let J := Equiv.piCongrLeft (fun α => w.ConvexMeasureNs1206 sc (Q α) (p α)) d G
  have matrix_eq_zero_lem_168 : ∀ a, J (d (Sum.inl a)) = J' a := fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h := convex_measure_eq_of_zmod_lem_618 d (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (hA J)
  simp only [matrix_eq_zero_lem_168] at h
  exact h

private theorem nat_deg_sum_iff_lem {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : ℕ} (hq : 0 < q) {lo U : ℝ}
    (h_mem_hyp_3974 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by norm_num : (3 : ℝ) ≤ 10) (h3.trans hT))
  have hlq : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have haq : (q : ℝ) * T ^ 10 = Real.exp (Real.log q + 10 * Real.log T) := by
    rw [Real.exp_add, Real.exp_log polynomial_rings_eq_lem_1442, show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log val_fld_2864]
  have matrix_linear_eq_lem_6442 : (2 : ℝ) ≤ Real.exp (20 * Real.log T) := by
    have := Real.add_one_le_exp (20 * Real.log T)
    linarith
  have h_step_hyp_54484 : (2 : ℝ) ≤ Real.exp (30 * Real.log T) := by
    have := Real.add_one_le_exp (30 * Real.log T)
    linarith
  set M : ℝ := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have prop_fld_1538 : 0 < M := lt_of_lt_of_le (Real.exp_pos lo) (le_max_right _ _)
  have polynomial_rings_lt_lem_106 : (q : ℝ) * T ^ 10 + 1 ≤ Real.exp U := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * T ^ 10 := by
      have : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num) (by norm_num)).trans hT))
      nlinarith
    have h2 : (q : ℝ) * T ^ 10 * Real.exp (20 * Real.log T) ≤ Real.exp U := by
      rw [haq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hb1 : Real.exp lo + 1 ≤ Real.exp U := by
    have h1 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (U - 30 * Real.log T) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (U - 30 * Real.log T) * Real.exp (30 * Real.log T) = Real.exp U := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hM1 : M + 1 ≤ Real.exp U := by
    rcases max_cases ((q : ℝ) * T ^ 10) (Real.exp lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hM, h] <;> assumption
  refine ⟨⌈M⌉₊, Nat.ceil_pos.2 prop_fld_1538, (le_max_left _ _).trans (Nat.le_ceil M), ?_, ?_⟩
  · have hc : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil M)
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos lo) hc)]
    exact hc
  · have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.2 prop_fld_1538
    rw [Real.log_le_iff_le_exp hc0]
    exact (Nat.ceil_lt_add_one prop_fld_1538.le).le.trans hM1

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
private theorem convex_measure_exists_of_log_lem {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)] {lo U : ℝ}
    (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) (IsContExistsPred12 : σ' → ℕ)
    (h_prod_ne_zero_hyp_8 : ∀ a, 0 < IsContExistsPred12 a)
    (h_ne_zero_hyp_738 : ∀ a, (q (d (Sum.inl a)) : ℝ) * T ^ 10 ≤ IsContExistsPred12 a ∧ lo ≤ Real.log (IsContExistsPred12 a) ∧ Real.log (IsContExistsPred12 a) ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, 0 < Q α) ∧ (∀ a, Q (d (Sum.inl a)) = IsContExistsPred12 a) ∧
      ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := by
  choose TensorLiouvilleNs94 h_step_hyp_19510 using fun b : σ'' =>
    nat_deg_sum_iff_lem hT (Nat.pos_of_neZero (q (d (Sum.inr b)))) (h_mem_hyp_3974 (d (Sum.inr b))) hlo
  refine ⟨fun α => Sum.elim IsContExistsPred12 TensorLiouvilleNs94 (d.symm α), fun α => ?_, fun a => by simp, fun α => ?_⟩
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using h_prod_ne_zero_hyp_8 a
    · simpa using (h_step_hyp_19510 b).1
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using h_ne_zero_hyp_738 a
    · simpa using (h_step_hyp_19510 b).2

private theorem sqrt_le_lem_92 {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (x : ℝ) :
    x * Real.sqrt a ≤ (x * Real.sqrt (a / b) + e) * Real.sqrt b := by
  have finrank_le_lem_260 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div' a hb.le, div_mul_cancel₀ _ finrank_le_lem_260.ne']
  have : (x * Real.sqrt (a / b) + e) * Real.sqrt b = x * Real.sqrt a + e * Real.sqrt b := by
    rw [add_mul, mul_assoc, h]
  rw [this]
  have : 0 ≤ e * Real.sqrt b := mul_nonneg he finrank_le_lem_260.le
  linarith

end Lemmas

theorem log_le_lem_1134 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 < Fintype.card σ' →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (fun a => P (d (Sum.inl a))) (fun a => q (d (Sum.inl a))) (D + S₁ ^ 6 * Real.log S)
          (R + h_step_hyp_30626) (o + 2 * h_step_hyp_30626) (ε * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc),
        s'.y = IsZmodZmodPropPred18 d s.y ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η fun a => P (d (Sum.inl a))) s'.y lo (U - 10 * Real.log sc.T)
            (δ * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 σ' σ'' _ _ _ _ d hT _ hSup h_step_hyp_2238 _ _ _ _ hr hR _
    hD h_mem_hyp_3974 prop_fld_2134 _ _ hσ' s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by simpa using prop_fld_2134
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 0 ≤ Real.log sc.T :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have ho : 0 ≤ o₁ sc := Real.rpow_nonneg val_fld_2864.le _
  have h_card_lt_hyp_28 : (0 : ℝ) < Fintype.card σ' := by exact_mod_cast hσ'
  have h_step_hyp_59072 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hr.prop_fld_2148
  have hS : (0 : ℝ) ≤ S := le_trans (by norm_num) hr.prop_fld_1016
  refine ⟨⟨fun a => s.ζ (d (Sum.inl a)), fun a => s.good (d (Sum.inl a)), IsZmodZmodPropPred18 d s.y, ?_, ?_⟩, rfl, ?_⟩
  · have hR' : R ≤ S₁ := by linarith
    have hD' : D ≤ S / 10 ^ 9 :=
      hD.trans (div_le_div_of_nonneg_left hS (by norm_num) (by norm_num))
    exact log_prop_lem_2 hr hR' hD' (convex_measure_prop_lem_496 _ s.rat)
  · intro X hX
    have h1 := convex_measure_prop_lem_240 d s.sum_ne_zero_of_abs_lem X hX
    rw [convex_measure_eq_of_zmod_lem_182 d (fun α => (s.ζ α).toConvexMeasureNs1988) X hX] at h1
    exact h1.trans (sqrt_le_lem_92 h_step_hyp_59072 h_card_lt_hyp_28 ho ε)
  · intro δ hA Q' _ hQ' diff_on_diff_exists_lem_8 J'
    obtain ⟨Q, h_ne_zero_hyp_604, h_ne_zero_hyp_738, hQ⟩ := convex_measure_exists_of_log_lem d hT.1 h_mem_hyp_3974 hlo Q' (fun a => Nat.pos_of_neZero (Q' a))
      (fun a => ⟨hQ' a, (diff_on_diff_exists_lem_8 a).1, (diff_on_diff_exists_lem_8 a).2.trans (by linarith)⟩)
    have : ∀ α, NeZero (Q α) := fun α => ⟨(h_ne_zero_hyp_604 α).ne'⟩
    have h_disjoint_hyp_26 : ∀ b, Nonempty (w.ConvexMeasureNs1206 sc (Q (d (Sum.inr b))) (convexMeasureDef_770 h η P (d (Sum.inr b)))) := fun b =>
      (hSup _ (h_step_hyp_2238 (d (Sum.inr b)))).1 _ (hQ _).2.1 ((hQ _).2.2.trans (by linarith))
    have hA' : ∀ J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η P α),
        Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s.y (δ * Real.sqrt (Fintype.card σ)) :=
      fun J => hA Q (fun α => (hQ α).1) (fun α => (hQ α).2) J
    exact polynomial_rings_prop_lem_1776 (convex_measure_prop_lem_648 d Q h_disjoint_hyp_26 hA' Q' h_ne_zero_hyp_738 J') (sqrt_le_lem_92 h_step_hyp_59072 h_card_lt_hyp_28 ho δ)

end ArtinDedekindLSeries.CoreArithmeticNs2200
