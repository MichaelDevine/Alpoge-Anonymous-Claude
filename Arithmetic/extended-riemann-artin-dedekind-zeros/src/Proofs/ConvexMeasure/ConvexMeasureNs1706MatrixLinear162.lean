module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1706

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def matrixLinearDef_162 (N s : ℕ) [NeZero N] [NeZero s] : ZMod (N * s) ≃ ZMod s × ZMod N where
  toFun x := (((x.val / N : ℕ) : ZMod s), ((x.val % N : ℕ) : ZMod N))
  invFun p := ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s))
  left_inv x := by
    have hN : 0 < N := NeZero.pos N
    have hx : x.val < N * s := ZMod.val_lt x
    show ((N * ((x.val / N : ℕ) : ZMod s).val + ((x.val % N : ℕ) : ZMod N).val : ℕ) : ZMod (N * s)) = x
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hx), ZMod.val_natCast_of_lt (Nat.mod_lt _ hN),
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hN : 0 < N := NeZero.pos N
    have h1 : p.1.val < s := ZMod.val_lt p.1
    have h2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : N * p.1.val + p.2.val < N * s :=
      calc N * p.1.val + p.2.val < N * p.1.val + N := Nat.add_lt_add_left h2 _
        _ = N * (p.1.val + 1) := by ring
        _ ≤ N * s := Nat.mul_le_mul_left _ h1
    have core_arithmetic_eq_lem_15176 : ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val = N * p.1.val + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    have hd : (N * p.1.val + p.2.val) / N = p.1.val := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
    have hm : (N * p.1.val + p.2.val) % N = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    show (((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val / N : ℕ) : ZMod s),
      ((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val % N : ℕ) : ZMod N)) = p
    rw [core_arithmetic_eq_lem_15176, hd, hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem convex_measure_eq_of_zmod_lem_52 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (matrixLinearDef_162 N s x).1.val = x.val / N :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt x))

theorem convex_measure_eq_of_zmod_lem_606 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (matrixLinearDef_162 N s x).2.val = x.val % N :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N))

def IsMvpolyPolyEqPred34 (N s Q Q₂ : ℕ) [NeZero N] [NeZero s] :
    (ZMod Q × ZMod (N * s)) × ZMod Q₂ ≃ (ZMod Q × ZMod s) × (ZMod Q₂ × ZMod N) where
  toFun p := ((p.1.1, (matrixLinearDef_162 N s p.1.2).1), (p.2, (matrixLinearDef_162 N s p.1.2).2))
  invFun q := ((q.1.1, (matrixLinearDef_162 N s).symm (q.1.2, q.2.2)), q.2.1)
  left_inv p := by simp
  right_inv q := by simp

theorem convex_measure_le_lem_1540 {R : Type} [CommRing R] (Q b a r : ℕ) (hb : b < Q) (hx : a + r < Q) :
    ((((b + (a + r)) % Q : ℕ)) : R) - (r : R) +
        (bif decide (b + a < Q ∧ Q ≤ b + a + r) then (Q : R) else 0) =
      ((b + a : ℕ) : R) - bif decide (Q ≤ b + a) then (Q : R) else 0 := by
  by_cases h1 : Q ≤ b + a
  · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
    rw [h2, decide_eq_false h3, decide_eq_true h1, cond_false, cond_true, Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases h3 : Q ≤ b + a + r
    · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h4 : b + a < Q ∧ Q ≤ b + a + r := ⟨by omega, h3⟩
      rw [h2, decide_eq_true h4, decide_eq_false h1, cond_false, cond_true, Nat.cast_sub (by omega)]
      push_cast; ring
    · have h4 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h4, decide_eq_false h1, cond_false]
      push_cast; ring

theorem convex_measure_le_of_zmod_lem_124 (N : ℕ) [NeZero N] {Q s : ℕ} [NeZero Q] [NeZero s] {B : towerBound → ZMod Q}
    {X : towerBound → ZMod (N * s)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) :
    card_abs_prod_le_lem (fun ω => (B ω).val + N * ((X ω).val / N) < Q ∧ Q ≤ (B ω).val + (X ω).val) ≤ (N : ℝ) / Q := by
  classical
  refine (CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h (fun z : ZMod Q × ZMod (N * s) =>
    z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val)).trans_le ?_
  rw [ComplexAnalyticNs196.card_abs_prod_le_lem, Fintype.card_prod, ZMod.card, ZMod.card]
  have hN : 0 < N := NeZero.pos N
  have hcard : ∀ inst : DecidablePred (fun z : ZMod Q × ZMod (N * s) =>
      z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val),
      (@Finset.filter _ _ inst Finset.univ).card ≤ (N * s) * N := by
    intro inst
    calc _ ≤ ((Finset.univ : Finset (ZMod (N * s))) ×ˢ Finset.range N).card := by
          refine Finset.card_le_card_of_injOn (fun z => (z.2, z.1.val + z.2.val - Q)) ?_ ?_
          · intro z hz
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
            have hd := Nat.div_add_mod z.2.val N
            have hr := Nat.mod_lt z.2.val hN
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
              Set.mem_Iio, true_and]
            omega
          · intro z hz z' hz' h_eq_hyp_7932
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
            simp only [Prod.mk.injEq] at h_eq_hyp_7932
            obtain ⟨h2, h1⟩ := h_eq_hyp_7932
            rw [h2] at h1 hz
            have : z.1.val = z'.1.val := by omega
            exact Prod.ext (ZMod.val_injective _ this) h2
      _ = (N * s) * N := by simp [Finset.card_product]
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hpos : (0 : ℝ) < ((Q * (N * s) : ℕ) : ℝ) := by
    have : 0 < Q * (N * s) := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos hQ]
  calc _ ≤ ((N * s * N : ℕ) : ℝ) * Q := by gcongr; exact hcard _
    _ = _ := by push_cast; ring

theorem convex_measure_eq_lem_2290 {e : towerBound → Bool} (he : Loc e) : H e = Real.binEntropy (card_abs_prod_le_lem fun ω => e ω = true) := by
  have hs := CombinatoricsGraphNs104.sum_mem_lem_1544 he (s := Finset.univ) (fun _ => Finset.mem_univ _)
  rw [Fintype.sum_bool] at hs
  rw [H, finsum_eq_sum_of_fintype, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← hs, add_sub_cancel_left]

theorem convex_measure_eq_lem_3740 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ Δ : Type} [AddGroup Δ] (P : towerBound → Γ)
    (B₂ : towerBound → Δ) (g : Γ → Δ) : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 P B₂) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 P fun o => B₂ o + g (P o)) := by
  refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω + g (P ω) = B₂ ω' + g (P ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω = B₂ ω' := congrArg Prod.snd h
    exact Prod.ext h1 (show B₂ ω + g (P ω) = B₂ ω' + g (P ω') by rw [h1, h2])

theorem convex_measure_le_lem_494 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ Δ Θ : Type} [AddGroup Δ]
    {P : towerBound → Γ} {M M' : towerBound → Δ} {e : towerBound → Θ} (hP : Loc P) (hM : Loc M) (he : Loc e) (c : Θ → Δ)
    (h : ∀ o, M' o = M o + c (e o)) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 P M')) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 P M)) ≤ 2 * √(H e) := by
  have hM' : Loc M' := (hM.mvpoly_poly_eq_lem_28 he).convex_measure_eq_lem_7476 fun ω ω' h' => by
    have h1 : M ω = M ω' := congrArg Prod.fst h'
    have h2 : e ω = e ω' := congrArg Prod.snd h'
    rw [h ω, h ω', h1, h2]
  have hA : Loc (mvpoly_poly_eq_lem_28 P M') := hP.mvpoly_poly_eq_lem_28 hM'
  have hA' : Loc (mvpoly_poly_eq_lem_28 P M) := hP.mvpoly_poly_eq_lem_28 hM
  have f1 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M') (mvpoly_poly_eq_lem_28 P M)) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M) e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M ω = M ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h ω, h ω', h1, h2, h3]
  have f2 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M') (mvpoly_poly_eq_lem_28 P M)) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M') e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M' ω = M' ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    have h4 : M ω = M ω' := by
      rw [eq_sub_of_add_eq (h ω).symm, eq_sub_of_add_eq (h ω').symm, h2, h3]
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h1, h2, h4]
  have e1 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M') (mvpoly_poly_eq_lem_28 P M)) - H (mvpoly_poly_eq_lem_28 P M) ≤ H e := by
    have := log_card_sum_le_lem_82 (hA'.mvpoly_poly_eq_lem_28 he) f1
    have := convex_measure_le_lem_106 hA' he
    linarith
  have e2 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M') (mvpoly_poly_eq_lem_28 P M)) - H (mvpoly_poly_eq_lem_28 P M') ≤ H e := by
    have := log_card_sum_le_lem_82 (hA.mvpoly_poly_eq_lem_28 he) f2
    have := convex_measure_le_lem_106 hA he
    linarith
  calc dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 P M')) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 P M))
      ≤ √(H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M') (mvpoly_poly_eq_lem_28 P M)) - H (mvpoly_poly_eq_lem_28 P M)) +
          √(H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 P M') (mvpoly_poly_eq_lem_28 P M)) - H (mvpoly_poly_eq_lem_28 P M')) := convex_measure_le_lem_2762 hA hA'
    _ ≤ √(H e) + √(H e) := add_le_add (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    _ = 2 * √(H e) := by ring

theorem zmod_prop_lem_34 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {q₀ m s Q Q₂ : ℕ} [NeZero q₀] [NeZero s] [NeZero Q] [NeZero Q₂]
    (h_step_hyp_4534 : q₀ ^ m * s ≤ Q) (h2 : 2 * q₀ ^ m ≤ Q)
    {B : towerBound → ZMod Q} {X : towerBound → ZMod (q₀ ^ m * s)} {B₂ : towerBound → ZMod Q₂}
    (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B X) B₂)) (U : towerBound → ZMod s) (hU : ∀ o, (U o).val = (X o).val / q₀ ^ m)
    (X₀ : towerBound → ZMod (q₀ ^ m)) (h_step_hyp_40824 : ∀ o, (X₀ o).val = (X o).val % q₀ ^ m) :
    ∃ M : towerBound → ZMod Q₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 M X₀) ∧
      (∀ o, B₂ o + ((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ZMod Q₂) = M o + ((X₀ o).val : ZMod Q₂)) ∧
      ∀ y : w.A.M.F, ConvexMeasureConeNs2 (fun o => B₂ o + ((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ZMod Q₂)) y →
        tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) B₂)) ≤
          tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) + 2 * norm_integral_eq_of_measurable_lem y * Real.sqrt (Real.binEntropy ((q₀ ^ m : ℕ) / (Q : ℝ))) := by
  classical
  obtain ⟨hBX, hB₂, hi⟩ := convex_measure_iff_lem_102.mp hu
  set L : towerBound → ZMod Q₂ := fun o => B₂ o + ((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ZMod Q₂) with h_log_abs_hyp_20
  have hL : MatrixLinearNs1134 L ∧ Indep L (mvpoly_poly_eq_lem_28 B X) :=
    Indep.wittSubspaceDef_454 hB₂ hi.symm fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight (((z.1 + (((z.2.val : ℤ)) : ZMod Q)).val : ZMod Q₂))
  have hUX : ∀ o, matrixLinearDef_162 (q₀ ^ m) s (X o) = (U o, X₀ o) := fun o =>
    Prod.ext (ZMod.val_injective _ ((convex_measure_eq_of_zmod_lem_52 _ _ _).trans (hU o).symm))
      (ZMod.val_injective _ ((convex_measure_eq_of_zmod_lem_606 _ _ _).trans (h_step_hyp_40824 o).symm))
  have hsplit : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) (mvpoly_poly_eq_lem_28 L X₀)) := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.mpr ⟨hBX, hL.1, hL.2.symm⟩)
      (IsMvpolyPolyEqPred34 (q₀ ^ m) s Q Q₂)
    have he : (fun ω => IsMvpolyPolyEqPred34 (q₀ ^ m) s Q Q₂ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B X) L ω)) = mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) (mvpoly_poly_eq_lem_28 L X₀) := by
      funext o
      show ((B o, (matrixLinearDef_162 (q₀ ^ m) s (X o)).1), (L o, (matrixLinearDef_162 (q₀ ^ m) s (X o)).2)) = _
      rw [hUX o]
    rw [he] at h
    exact h
  obtain ⟨h_supp_subset_hyp_34, h_le_hyp_13994, hind⟩ := convex_measure_iff_lem_102.mp hsplit
  obtain ⟨h_step_hyp_10218, h_step_hyp_53230, h_le_hyp_4282⟩ := convex_measure_iff_lem_102.mp h_le_hyp_13994
  set M : towerBound → ZMod Q₂ := fun o => L o - ((X₀ o).val : ZMod Q₂) with h_step_hyp_22732
  have h_step_hyp_55600 : MatrixLinearNs1134 M ∧ Indep M X₀ :=
    Indep.wittSubspaceDef_454 h_step_hyp_10218 h_le_hyp_4282 fun r : ZMod (q₀ ^ m) => Equiv.subRight ((r.val : ℕ) : ZMod Q₂)
  have h_step_hyp_25516 : IsConvexMeasureEqPred184 M (mvpoly_poly_eq_lem_28 L X₀) :=
    CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 L X₀) fun z => z.1 - ((z.2.val : ℕ) : ZMod Q₂)
  refine ⟨M, convex_measure_iff_lem_102.mpr ⟨h_step_hyp_55600.1, h_step_hyp_53230, h_step_hyp_55600.2⟩, fun o => (sub_add_cancel (L o) _).symm, ?_⟩
  intro y hy
  set g : ZMod Q × ZMod s → ZMod Q₂ := fun p =>
    ((p.1.val + q₀ ^ m * p.2.val : ℕ) : ZMod Q₂) -
      bif decide (Q ≤ p.1.val + q₀ ^ m * p.2.val) then (Q : ZMod Q₂) else 0 with h_step_hyp_50890
  set c : Bool → ZMod Q₂ := fun b => bif b then (Q : ZMod Q₂) else 0 with h_step_hyp_53444
  set e : towerBound → Bool := fun o => decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
    Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) with h_step_hyp_48986
  have hx : ∀ o, q₀ ^ m * (U o).val + (X₀ o).val = (X o).val := fun o => by
    rw [hU o, h_step_hyp_40824 o]; exact Nat.div_add_mod _ _
  have h_le_hyp_6800 : ∀ o, (fun o => B₂ o + g (mvpoly_poly_eq_lem_28 B U o)) o = M o + c (e o) := by
    intro o
    have h_val_lt_hyp_24 : (X o).val < Q := lt_of_lt_of_le (ZMod.val_lt _) h_step_hyp_4534
    have hs : (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val = ((B o).val + (q₀ ^ m * (U o).val + (X₀ o).val)) % Q := by
      rw [hx o]
      show (B o + (((X o).val : ℤ) : ZMod Q)).val = _
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_val_lt_hyp_24]
    have key := convex_measure_le_lem_1540 (R := ZMod Q₂) Q (B o).val (q₀ ^ m * (U o).val) (X₀ o).val (ZMod.val_lt _)
      (by rw [hx o]; exact h_val_lt_hyp_24)
    show B₂ o + ((((B o).val + q₀ ^ m * (U o).val : ℕ) : ZMod Q₂) -
        bif decide (Q ≤ (B o).val + q₀ ^ m * (U o).val) then (Q : ZMod Q₂) else 0) =
      B₂ o + (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) o).val : ℕ) : ZMod Q₂) - ((X₀ o).val : ZMod Q₂) +
        bif decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
          Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) then (Q : ZMod Q₂) else 0
    rw [hs]
    linear_combination (-1 : ZMod Q₂) * key
  have h_step_hyp_41440 : Loc e := (h_supp_subset_hyp_34.1.mvpoly_poly_eq_lem_28 h_step_hyp_53230.1).convex_measure_eq_lem_7476 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) X₀)
    fun z => decide (z.1.1.val + q₀ ^ m * z.1.2.val < Q ∧ Q ≤ z.1.1.val + q₀ ^ m * z.1.2.val + z.2.val))
  have hdist := convex_measure_le_lem_494 w.A.toConvexMeasureNs210 (M' := fun o => B₂ o + g (mvpoly_poly_eq_lem_28 B U o)) h_supp_subset_hyp_34.1 h_step_hyp_55600.1.1
    h_step_hyp_41440 c h_le_hyp_6800
  have hpr : card_abs_prod_le_lem (fun ω => e ω = true) ≤ ((q₀ ^ m : ℕ) : ℝ) / Q := by
    refine le_of_eq_of_le ?_ (convex_measure_le_of_zmod_lem_124 (q₀ ^ m) hBX)
    refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ?_
    simp only [h_step_hyp_48986, decide_eq_true_eq]
    rw [← hU ω, ← hx ω]
    constructor <;> intro h <;> omega
  have h_ne_zero_hyp_118 : ((q₀ ^ m : ℕ) : ℝ) / Q ≤ 2⁻¹ := by
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    rw [div_le_iff₀ hQ]
    have : ((2 * q₀ ^ m : ℕ) : ℝ) ≤ Q := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  have hp0 : 0 ≤ card_abs_prod_le_lem (fun ω => e ω = true) := CombinatoricsGraphNs104.convex_measure_le_lem_3616 _
  have hH : H e ≤ Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q) := by
    rw [convex_measure_eq_lem_2290 h_step_hyp_41440]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hpr.trans h_ne_zero_hyp_118⟩ ⟨hp0.trans hpr, h_ne_zero_hyp_118⟩ hpr
  have h_inj_hyp_40 : Indep (mvpoly_poly_eq_lem_28 B U) M := hind.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_step_hyp_25516
  have prod_prop_lem : tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) M)) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 M) := by
    rw [(convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_inj_hyp_40).1, convex_measure_eq_lem_500,
      CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 hind (convex_measure_eq_lem_3042 h_supp_subset_hyp_34.1) (convex_measure_eq_lem_6708 h_supp_subset_hyp_34.1) ((convex_measure_eq_lem_6708 h_step_hyp_55600.1.1).mono h_step_hyp_25516)
        (hy.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 L X₀)), convex_measure_eq_lem_500]
  have habs := abs_le_lem_896 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) fun o => B₂ o + g (mvpoly_poly_eq_lem_28 B U o)))
    (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) M))
  have hsq : √(H e) ≤ √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) := Real.sqrt_le_sqrt hH
  have hn := convex_measure_eq_zero_lem_728 y
  have h3 : norm_integral_eq_of_measurable_lem y * dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) fun o => B₂ o + g (mvpoly_poly_eq_lem_28 B U o)))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B U) M)) ≤
      2 * norm_integral_eq_of_measurable_lem y * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) :=
    calc _ ≤ norm_integral_eq_of_measurable_lem y * (2 * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hn
      _ = _ := by ring
  rw [convex_measure_eq_lem_3740 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B U) B₂ g]
  have h1 := (abs_le.mp habs).2
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1706
