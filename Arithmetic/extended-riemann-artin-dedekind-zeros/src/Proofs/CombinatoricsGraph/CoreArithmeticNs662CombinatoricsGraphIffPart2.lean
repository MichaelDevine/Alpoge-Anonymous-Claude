module

public import Proofs.CoreArithmetic.CoreArithmeticNs662Abs378Part2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiSplitPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraph734

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset matrixDef_658} {j : ℕ} {L : ℝ}

private theorem combinatorics_graph_iff_lem_380 (Y : ConvexMeasureNs106 matrixDef_658) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : CMFieldProperties I j) :
    (g • ω).convexMeasureDef_462 Y = (g • ω').convexMeasureDef_462 Y ↔ ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y := by
  simp only [CMFieldProperties.combinatorics_graph_eq_lem_5206, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

private theorem combinatorics_graph_iff_lem_310 (h : I ⊆ J) (h' : I' ⊆ J) (matrix_eq_zero_lem_168 : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → ConvexMeasureNs406 matrixDef_658} {x' : ConvexMeasureNs406 matrixDef_658} (hx : ∀ i, (x i).ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : CMFieldProperties J j) :
    IsCoreArithmeticIffPred48 (absDef_378 x I E j) x' I' j q (g • a.tensor_liouville_le_lem_2 h, g' • a.tensor_liouville_le_lem_2 h') (g • b.tensor_liouville_le_lem_2 h, g' • b.tensor_liouville_le_lem_2 h') ↔
      absDef_378 (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => CMFieldProperties.inj_eq_lem_466 h h' matrix_eq_zero_lem_168
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      fun e => Prod.ext_iff.1 (congrArg (fun ω => (g • ω.tensor_liouville_le_lem_2 h, g' • ω.tensor_liouville_le_lem_2 h')) e)⟩
  · have ht : 0 < (t : ℝ) := hE t t.2
    show ((g • a.tensor_liouville_le_lem_2 h).convexMeasureDef_462 (x i t) = (g • b.tensor_liouville_le_lem_2 h).convexMeasureDef_462 (x i t) ∧
        (g' • a.tensor_liouville_le_lem_2 h').convexMeasureDef_462 (x' t) = (g' • b.tensor_liouville_le_lem_2 h').convexMeasureDef_462 (x' t)) ↔
      a.convexMeasureDef_462 ((x i).add x' t) = b.convexMeasureDef_462 ((x i).add x' t)
    rw [combinatorics_graph_iff_lem_380, combinatorics_graph_iff_lem_380, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      CMFieldProperties.combinatorics_graph_iff_lem_230 h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem log_le_lem_846 {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := one_div_pos.2 (by linarith)
  have abs_sum_le_lem_246 : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo : 0 < lo * B := (mul_pos (mul_pos abs_sum_le_lem_246 hm) hA).trans_le h1
  have core_arithmetic_eq_lem_15176 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ abs_sum_le_lem_246]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu)]
  have l1 := Real.one_sub_inv_le_log_of_pos abs_sum_le_lem_246
  have sqrtNormIntegralDef := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (mul_pos (mul_pos abs_sum_le_lem_246 hm) hA) h1
  have a2 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by rintro rfl; simp at hlo) hB.ne', Real.log_mul (mul_pos abs_sum_le_lem_246 hm).ne' hA.ne',
    Real.log_mul abs_sum_le_lem_246.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (mul_pos hw0 hm).ne' hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  have e2 : (2 : ℝ) / k = 2 * (1 / k) := by ring
  constructor <;> linarith

private theorem abs_le_of_disjoint_lem_2 (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : WittSubspaceNs138 E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : ConvexMeasureNs406 matrixDef_658, Local2 (I ∪ I') E x →
      Local2 (I ∪ I') E x' → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' →
        integralDef_22 (x.add x') (I ∪ I') j ≤ integralDef_22 x I j + integralDef_22 x' I' j ∧
        integralDef_22 x I j + integralDef_22 x' I' j ≤ integralDef_22 (x.add x') (I ∪ I') j + K * (absDef_16 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := combinatorics_graph_le_of_disjoint_lem_2 I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.tensor_liouville_le_lem_6 (Fin.last n); positivity,
    fun j hj x x' hx hx' hxI h_mem_hyp_3220 => ?_⟩
  have hS (y) (hy : Local2 (I ∪ I') E y) :=
    combinatorics_graph_prop_of_sum_lem_8 hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) : 0 < e α.succ := (he.tensor_liouville_le_lem_6 _).trans_lt (hs α)
  have := log_exp_le_lem_174 j
  have matrix_linear_le_lem_250 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have h_eq_hyp_1008 (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (h_mem_hyp_3220.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (combinatorics_graph_le_lem_1734 hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, matrix_linear_le_lem_250 α]
    exact mul_le_mul_of_nonneg_left (h_eq_hyp_1008 α).1 (sub_nonneg.2 (hs α).le)
  · have h3 : e (Fin.last n) * |C| / 2 * (absDef_16 j * (j + 1)) =
        absDef_16 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
      rw [← sum_mul, he.sum_mem_lem_2082]; ring
    rw [h3, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, matrix_linear_le_lem_250 α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(h_eq_hyp_1008 α).2]

theorem abs_le_of_disjoint_lem [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → ConvexMeasureNs406 matrixDef_658}
    {x' : ConvexMeasureNs406 matrixDef_658} (hx : ∀ i, Local2 (I ∪ I') E (x i)) (hx' : Local2 (I ∪ I') E x')
    (h : ∀ i, (x i).ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : CoreArithmeticNs104 ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      TensorLiouvilleNs148 C.φ j L →
      |(C.coreArithmeticDef_44 (absDef_378 (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - integralDef_22 ((x i).add x') (I ∪ I') j) -
        C.coreArithmeticDef_44 (absDef_378 x I E j) fun i => β i - integralDef_22 (x i) I j + L * (MatrixLinearNs596 (I ∪ I') j - MatrixLinearNs596 I j)| ≤
      L * (2 / 2 ^ j) + K * (absDef_16 j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := tensor_liouville_exists_lem_56 hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := abs_le_of_disjoint_lem_2 hd he
  obtain ⟨c, hc⟩ := card_exists_of_disjoint_lem subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have h_le_hyp_8106 := (card_le_card subset_union_right).trans hj'
  haveI := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem ((card_le_card subset_union_left).trans hj')
  haveI := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem h_le_hyp_8106
  haveI := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj'
  obtain ⟨m, lo, hi, g, h_le_hyp_15048, h_lt_hyp_1426, h1, h2, h_step_hyp_51620⟩ := hc j hj
  have hc0 := h_step_hyp_51620 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := h_le_hyp_15048.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  let τ := fun c (ω : CMFieldProperties (I ∪ I') j) =>
    ((g c).1 • ω.tensor_liouville_le_lem_2 subset_union_left, (g c).2 • ω.tensor_liouville_le_lem_2 subset_union_right)
  have hτ := fun c =>
    combinatorics_graph_iff_lem_310 subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, h_step_hyp_27290, h_step_hyp_31526⟩ := C.log_card_le_lem_274 (absDef_378 x I E j) hC he hL hx'.1 hx'.2.2 h_le_hyp_8106
  have lc := log_le_lem_846 (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast h_le_hyp_15048.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have h_log_le_hyp_546 : Real.log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 h_lt_hyp_1426)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c), (by positivity : (0 : ℝ) ≤ c)]
  have hY := he.tensor_liouville_le_lem_6 (Fin.last n)
  have := log_exp_le_lem_174 j
  have := Real.log_natCast_nonneg (Fintype.card (MatrixLinearStruct4 I'))
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.log_le_of_abs_lem_4 τ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (h_step_hyp_51620 a a').2)
      (fun i => β i - integralDef_22 ((x i).add x') (I ∪ I') j - L * Real.log m)
    simp only [hC.abs_le_lem_2114 he hL, sub_add_cancel, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.core_arithmetic_le_lem_5950 _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.witt_subspace_le_lem_906 he) h_log_le_hyp_546 (Real.log_natCast_nonneg m) (by positivity)
    simp only [MatrixLinearNs596] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have deriv_norm_integral_le_lem_2 := C.log_le_of_abs_lem_26 τ hτ (fun _ _ => Prod.ext_iff.2) h_le_hyp_15048
      (fun ⟨a, a'⟩ => by convert (h_step_hyp_51620 a a').1)
      (fun i => β i - integralDef_22 (x i) I j + L * (MatrixLinearNs596 (I ∪ I') j - MatrixLinearNs596 I j) - γ - L * Real.log lo)
    simp only [hC.abs_le_lem_2114 he hL, sub_add_cancel, hγ] at deriv_norm_integral_le_lem_2
    refine sub_le_iff_le_add'.2 (deriv_norm_integral_le_lem_2.trans (C.core_arithmetic_le_lem_5950 _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.tensor_liouville_le_lem_156 he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (absDef_16 j * (j + 1)) + e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I')) / L :=
      by positivity
    simp only [MatrixLinearNs596] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left h_log_le_hyp_546 (by positivity : 0 ≤ e (Fin.last n) * absDef_16 j)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
