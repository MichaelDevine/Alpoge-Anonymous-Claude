module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1372
public import Proofs.CoreArithmetic.CoreArithmeticNs2970CoreArithmetic2018
public import Proofs.CoreArithmetic.CoreArithmeticNs2970CoreArithmeticLog
public import Proofs.CoreArithmetic.CoreArithmeticNs2970ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2970CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs2970

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {Dg : ConvexMeasureNs90 W}

theorem combinatorics_graph_prop_of_card_zmod_lem_8 (PolynomialRingsNs2078 : WittSubspaceNs1120 Dg) {n r : ℕ} [NeZero (p ^ n)] {ν Θ Λ D : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D] {S : ℝ}
    (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁] (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × Λ) : ℝ) ≤ S) (X : Fin (r + 1) × ν → towerBound → D → ZMod q₁)
    {T : towerBound → Θ} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T)) (hH : H (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) ≤ S ^ 2)
    (B : Fin (r + 1) → WittSubspaceNs122)
    (hB : ∀ l, (B l).Is (mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).IsConvexMeasureLePred66 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
    (F₀ : Fin (r + 1) × ν → towerBound → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → towerBound → D → Fin (q₁ / p ^ n))
    (h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, card_abs_prod_le_lem (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (A : (Fin (r + 1) × ν) × Λ → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i, AnalyticZeroFree.ConvexMeasureNs1910 n (A i)) (ϱ : ℝ≥0) (h_le_hyp_520 : (ϱ : ℝ) ≤ S) (h_lt_hyp_82 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, A i 0 μ ≤ ϱ)
    (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (ArtinGaloisNs3170 h_step_hyp_54 : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → ArtinGaloisNs3170 x = h_step_hyp_54 x) → φ i t Y ArtinGaloisNs3170 = φ i t Y' h_step_hyp_54) :
    dist (coreArithmeticDef_1372 W B ϱ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A fun o i =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1 o) i.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o))
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A fun o i => R (F₀ i.1 o) i.2) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have diff_on_diff_exists_lem_8 := log_card_le_lem_154 X hU hH
  have h_le_hyp_2758 : ((p ^ n : ℕ) : ℝ) ≤ q₁ := by
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    push_cast
    nlinarith
  have hpq : p ^ n ≤ q₁ := by exact_mod_cast h_le_hyp_2758
  have hpos : 0 < q₁ / p ^ n := Nat.div_pos hpq (Nat.pos_of_ne_zero (NeZero.ne _))
  have hpr := combinatorics_graph_prop_of_zmod_lem hS hq₁ X hU hH F₀ Q h_eq_hyp_1298 hX
  have h_log_hyp_368 := log_card_zmod_le_lem_16 hpq X hU hH R
  have h_step_hyp_32046 : S ^ (-78 : ℝ) ≤ S ^ (-77 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  set SchemesCurvesNs450 : Fin (r + 1) × ν → towerBound → D → ZMod (p ^ n) := fun x o j => (((X x o j).val : ℕ) : ZMod (p ^ n))
    with h_ne_zero_hyp_1302
  set h_mvpoly_poly_eq_hyp_28 : Fin (r + 1) × ν → towerBound → D → Fin (q₁ / p ^ n) :=
    fun x o j => ⟨(X x o j).val / p ^ n % (q₁ / p ^ n), Nat.mod_lt _ hpos⟩ with hQx
  have h_mem_hyp_2456 : ∀ o, (∀ x j, X x o j = matrix_linear_exists_lem_22 (p ^ n) q₁ (F₀ x o j) (Q x o j)) → ∀ x, SchemesCurvesNs450 x o = F₀ x o ∧ h_mvpoly_poly_eq_hyp_28 x o = Q x o := by
    intro o h x
    have hlt : ∀ j, (F₀ x o j).val + p ^ n * (Q x o j : ℕ) < q₁ := by
      intro j
      have h1 : (F₀ x o j).val < p ^ n := ZMod.val_lt _
      have h2 : (Q x o j : ℕ) + 1 ≤ q₁ / p ^ n := (Q x o j).isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have zmodDef_48 : ∀ j, (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by
      intro j
      rw [h x j, matrix_linear_exists_lem_22, ZMod.val_natCast_of_lt (hlt j)]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · show (((X x o j).val : ℕ) : ZMod (p ^ n)) = F₀ x o j
      rw [zmodDef_48 j, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · apply Fin.ext
      simp only [hQx, zmodDef_48 j]
      have hp : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
        Nat.mod_eq_of_lt (Q x o j).isLt]
  have key := CoreArithmeticNs2970.core_arithmetic_prop_lem_2018 (W := W) PolynomialRingsNs2078 (rk := fun i : (Fin (r + 1) × ν) × Λ => i.1.1)
    hA h_lt_hyp_82 B (fun l => mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) hB
    (fun l => mvpoly_poly_eq_lem_28 T (mvpoly_poly_eq_lem_28 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))
    (fun _ => S ^ (-14 : ℝ)) (fun _ => S ^ (-13 : ℝ))
    (fun l => core_arithmetic_prop_of_log_card_lem_6 hS hq₁ X hU diff_on_diff_exists_lem_8 F₀ Q h_eq_hyp_1298 hpr l)
    (V := fun o => (T o, fun x j => Q x o j)) (E := fun o i => R (F₀ i.1 o) i.2)
    (core_arithmetic_eq_of_zmod_lem_248 F₀ Q h_eq_hyp_1298 R)
    (fun l o o' h => by
      funext x
      have h2 := congrFun (congrArg (fun z => z.2.1) h) ⟨x.1.1, x.2⟩
      simp only at h2
      simp only [h2])
    (fun l => core_arithmetic_le_of_zmod_lem_8 F₀ Q h_eq_hyp_1298 R l) u (fun i artin_galois_eq_lem_1714 Y => φ i artin_galois_eq_lem_1714.1 Y artin_galois_eq_lem_1714.2)
    (fun x t Y Y' h => hφ x t.1 Y Y' t.2 t.2 h fun _ _ => rfl)
    (fun l x hx o o' h => by
      have hT : T o = T o' := congrArg Prod.fst h
      have hF : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, F₀ y o = F₀ y o' := fun y =>
        congrFun (congrArg (fun z => z.2.1) h) y
      have hQ : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, Q y o = Q y o' := fun y =>
        congrFun (congrArg (fun z => z.2.2) h) y
      simp only
      rw [hT]
      apply hφ
      · intro j hj
        simp only [hF ⟨j.1, lt_of_lt_of_le hj hx⟩]
      · intro y hy
        exact hQ ⟨y, lt_of_lt_of_le hy hx⟩)
    (fun l => by
      obtain ⟨y₀, hfix, hd⟩ := convex_measure_le_lem_3832 (W := W) PolynomialRingsNs2078 (σ := {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l})
        (fun α => hA α) (fun α => h_lt_hyp_82 α) hS h_le_hyp_520 (core_arithmetic_prop_of_zmod_lem_48 F₀ Q h_eq_hyp_1298 R u φ hφ l)
        (V := mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
          (u i : ZMod (p ^ n)) * R (SchemesCurvesNs450 i.1.1 o) i.1.2 +
            φ i (T o) (fun j => if j.1.1 < l then R (SchemesCurvesNs450 j.1 o) j.2 else 0)
              fun x => if x.1 < l then h_mvpoly_poly_eq_hyp_28 x o else fun _ => ⟨0, hpos⟩)
        (hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
        (by
          intro o o' h
          have hT : T o = T o' := congrArg Prod.fst h
          have hX' : ∀ y : Fin (r + 1) × ν, y.1 < l → X y o = X y o' := fun y hy =>
            congrFun (congrArg Prod.snd h) ⟨y, hy⟩
          have e1 : ∀ y : Fin (r + 1) × ν, y.1 < l → SchemesCurvesNs450 y o = SchemesCurvesNs450 y o' := fun y hy => by
            simp only [h_ne_zero_hyp_1302, hX' y hy]
          have e2 : ∀ y : Fin (r + 1) × ν, y.1 < l → h_mvpoly_poly_eq_hyp_28 y o = h_mvpoly_poly_eq_hyp_28 y o' := fun y hy => by
            simp only [hQx, hX' y hy]
          have hY : (fun j : (Fin (r + 1) × ν) × Λ => if j.1.1 < l then R (SchemesCurvesNs450 j.1 o) j.2 else 0) =
              fun j => if j.1.1 < l then R (SchemesCurvesNs450 j.1 o') j.2 else 0 := by
            funext j
            split_ifs with hj
            · rw [e1 j.1 hj]
            · rfl
          have hQ' : (fun x : Fin (r + 1) × ν => if x.1 < l then h_mvpoly_poly_eq_hyp_28 x o else fun _ => (⟨0, hpos⟩ : Fin (q₁ / p ^ n))) =
              fun x => if x.1 < l then h_mvpoly_poly_eq_hyp_28 x o' else fun _ => ⟨0, hpos⟩ := by
            funext x
            split_ifs with hx
            · rw [e2 x hx]
            · rfl
          funext i
          simp only [hT, e1 i.1.1 i.2, hY, hQ'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans h_log_hyp_368)
        (le_trans (ConvexMeasureNs506.convex_measure_iff_lem_124 fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          have hr := fun x => h_mem_hyp_2456 o hc x
          simp only [(hr i.1.1).1]
          congr 1
          apply hφ
          · intro j hj
            simp only [if_pos (lt_trans hj i.2), (hr j.1).1]
          · intro x hx
            simp only [if_pos (lt_trans hx i.2), (hr x).2]) (hpr.trans h_step_hyp_32046))
      exact ⟨y₀, ConvexMeasureNs878.convex_measure_eq_lem_4428 (hB l) hfix, hd⟩)
    (fun l => by
      obtain ⟨z₀, hfix, hd⟩ := convex_measure_le_lem_3832 (W := W) PolynomialRingsNs2078 (σ := {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1})
        (fun α => hA α) (fun α => h_lt_hyp_82 α) hS h_le_hyp_520 (MatrixLinearNs1134.computable_eq_lem_10 (core_arithmetic_le_of_zmod_lem_8 F₀ Q h_eq_hyp_1298 R l))
        (V := fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (SchemesCurvesNs450 i.1.1 o) i.1.2)
        (hU.1.comp fun z (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => z.1 x.1)
        (by
          intro o o' h
          funext i
          have hX' := congrFun h ⟨i.1.1, i.2⟩
          simp only at hX'
          simp only [h_ne_zero_hyp_1302, hX'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans h_log_hyp_368)
        (le_trans (ConvexMeasureNs506.convex_measure_iff_lem_124 fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          simp only [(h_mem_hyp_2456 o hc i.1.1).1]) (hpr.trans h_step_hyp_32046))
      exact ⟨z₀, ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hfix (hoff l), hd⟩)
  refine key.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_hyp_27294 : (ϱ : ℝ) * S ^ (-14 : ℝ) ≤ S ^ (-13 : ℝ) := by
    have : S ^ (-13 : ℝ) = S * S ^ (-14 : ℝ) := by
      rw [show (-13 : ℝ) = 1 + (-14) by norm_num, Real.rpow_add hS0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right h_le_hyp_520 (by positivity)
  push_cast
  nlinarith [Real.rpow_nonneg hS0.le (-13 : ℝ)]

end ArtinDedekindLSeries.ArtinGaloisNs38
